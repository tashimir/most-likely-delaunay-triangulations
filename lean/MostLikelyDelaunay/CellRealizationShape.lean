-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.CellRealizationLattice

namespace MostLikelyDelaunay.CellRealization

open GridCurves VoronoiSegment

inductive Shape | cornerUp | cornerDown | straightUp | straightDown
  deriving DecidableEq, Repr

def entry : Shape → Dir
  | .cornerUp => .south
  | .cornerDown => .north
  | .straightUp | .straightDown => .west

def side : Shape → Dir
  | .cornerUp | .straightUp => .north
  | .cornerDown | .straightDown => .south

def sign : Shape → ℚ
  | .cornerUp | .straightUp => 1
  | .cornerDown | .straightDown => -1

def rotate (a : Dir) (u : Point) : Point :=
  match a with
  | .east => u
  | .north => (-u.2,u.1)
  | .west => (-u.1,-u.2)
  | .south => (u.2,-u.1)

def turn : Dir → Dir
  | .east => .north | .north => .west | .west => .south | .south => .east

def facing (a d : Dir) : Dir :=
  match a with
  | .east => d | .north => turn d | .west => turn (turn d) | .south => turn (turn (turn d))

theorem rotate_unit (a d : Dir) : rotate a (unit d) = unit (facing a d) := by
  cases a <;> cases d <;> norm_num [unit,rotate,facing,turn]

def fourth (s : Shape) (t : ℚ) : Point :=
  ((1-t^2)/(1+t^2), sign s*(2*t)/(1+t^2))

def localSites (s : Shape) (t : ℚ) : List Point := [unit .east,unit (entry s),unit (side s),fourth s t]

private theorem fourth_unit (s : Shape) (t : ℚ) : sq (fourth s t) (0,0) = 1 := by
  cases s <;> simp [VoronoiSegment.sq,fourth,sign] <;>
    field_simp [show 1+t^2 ≠ 0 by positivity] <;> ring

private theorem fourth_first (s : Shape) {t : ℚ} (ht : 0<t) (small : t<1/4) :
    0 < (fourth s t).1 ∧ (fourth s t).1 < 1 := by
  have hden : 0<1+t^2 := by positivity
  have ts : t^2<1 := by nlinarith [mul_pos (show 0<1-t by linarith) (show 0<1+t by linarith)]
  change 0<(1-t^2)/(1+t^2) ∧ (1-t^2)/(1+t^2)<1
  refine ⟨div_pos (by linarith) hden,(div_lt_iff₀ hden).2 ?_⟩
  nlinarith [sq_pos_of_pos ht]

private theorem fourth_ne (s : Shape) {t : ℚ} (ht : 0<t) (small : t<1/4) (d : Dir) :
    unit d ≠ fourth s t := by
  obtain ⟨positive,low⟩ := fourth_first s ht small
  intro eq
  have e := congrArg Prod.fst eq
  cases d <;> dsimp only [unit] at e <;> linarith

private theorem local_distinct (s : Shape) {t : ℚ} (ht : 0<t) (small : t<1/4) :
    (localSites s t).Nodup := by
  let z := fourth s t
  have E : unit .east ≠ z := fourth_ne s ht small _
  have N : unit .north ≠ z := fourth_ne s ht small _
  have W : unit .west ≠ z := fourth_ne s ht small _
  have S : unit .south ≠ z := fourth_ne s ht small _
  change [unit .east,unit (entry s),unit (side s),z].Nodup
  cases s <;> simp only [entry,side,List.nodup_cons,List.mem_cons,
      List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,not_or] <;>
    norm_num [unit] at E N W S ⊢ <;> aesop

private theorem local_unit (s : Shape) (t : ℚ) (u : Point) (h : u∈localSites s t) : sq u (0,0)=1 := by
  have card (d : Dir) : sq (unit d) (0,0)=1 := by cases d <;> norm_num [VoronoiSegment.sq,unit]
  rcases List.mem_cons.mp h with rfl|h
  · exact card _
  rcases List.mem_cons.mp h with rfl|h
  · exact card _
  rcases List.mem_cons.mp h with rfl|h
  · exact card _
  rw [List.mem_singleton] at h
  exact h ▸ fourth_unit s t

structure Cell where
  pos : Grid
  dir : Dir
  shape : Shape
  t : ℚ
deriving DecidableEq

def place (c : Cell) (u : Point) := shift (centre c.pos) (rotate c.dir u)
def vertices (c : Cell) := (localSites c.shape c.t).map (place c)
def ports (c : Cell) := [c.dir,facing c.dir (entry c.shape),facing c.dir (side c.shape)]

private theorem place_injective (c : Cell) : Function.Injective (place c) := by
  intro p q h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  cases hd : c.dir <;> apply Prod.ext <;> simp [place,shift,hd,rotate] at x y ⊢ <;> assumption

theorem vertices_four (c : Cell) (ht : 0<c.t) (small : c.t<1/4) : (vertices c).toFinset.card=4 := by
  unfold vertices
  rw [List.toFinset_card_of_nodup ((local_distinct c.shape ht small).map (place_injective c))]
  rfl

theorem vertices_unit (c : Cell) {x : Point} (hx : x∈vertices c) : sq x (centre c.pos)=1 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  have on := local_unit c.shape c.t u hu
  cases hd : c.dir <;> simp [place,shift,hd,rotate,VoronoiSegment.sq] at on ⊢ <;> linarith

theorem port_mem (c : Cell) {d : Dir} (hd : d ∈ ports c) :
    shift (centre c.pos) (unit d) ∈ vertices c := by
  have east : facing c.dir .east=c.dir := by cases c.dir <;> rfl
  rcases List.mem_cons.mp hd with h|h
  · refine List.mem_map.mpr ⟨unit .east,by simp [localSites],?_⟩
    simp [place,rotate_unit,east,h]
  rcases List.mem_cons.mp h with h|h
  · exact List.mem_map.mpr ⟨unit (entry c.shape),by simp [localSites],by simp [place,rotate_unit,h]⟩
  · rw [List.mem_singleton] at h
    exact List.mem_map.mpr ⟨unit (side c.shape),by simp [localSites],by simp [place,rotate_unit,h]⟩

end MostLikelyDelaunay.CellRealization
