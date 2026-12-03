-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.VoronoiSegment
import MostLikelyDelaunay.LatticePacking

namespace MostLikelyDelaunay.CellRealization

open GridCurves VoronoiSegment

abbrev Grid := ℤ × ℤ

inductive Dir | east | north | west | south
  deriving DecidableEq, Repr

def next (c : Grid) : Dir → Grid
  | .east => (c.1+1,c.2)
  | .north => (c.1,c.2+1)
  | .west => (c.1-1,c.2)
  | .south => (c.1,c.2-1)

def centre (c : Grid) : Point := (2*(c.1:ℚ),2*(c.2:ℚ))

def shift (c a : Point) : Point := (c.1+a.1,c.2+a.2)

def unit : Dir → Point
  | .east => (1,0)
  | .north => (0,1)
  | .west => (-1,0)
  | .south => (0,-1)

theorem centre_inj : Function.Injective centre := by
  intro a b h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  simp [centre] at x y
  exact Prod.ext x y

private theorem distance_formula (a b : Grid) :
    sq (centre a) (centre b) = 4*((((a.1-b.1)^2+(a.2-b.2)^2 : ℤ):ℚ)) := by
  simp [VoronoiSegment.sq,centre]; ring

private theorem step_pos {a b : Grid} (h : a≠b) :
    1 ≤ (a.1-b.1)^2+(a.2-b.2)^2 := by
  by_contra! fail
  have zero := sq_nonneg (a.1-b.1)
  have zero' := sq_nonneg (a.2-b.2)
  have h1 : (a.1-b.1)^2=0 := by omega
  have h2 : (a.2-b.2)^2=0 := by omega
  exact h (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)) (sub_eq_zero.mp (sq_eq_zero_iff.mp h2)))

theorem separated {a b : Grid} (h : a≠b) : 4≤sq (centre a) (centre b) := by
  rw [distance_formula]
  have H : (1:ℚ) ≤ (((a.1-b.1)^2+(a.2-b.2)^2:ℤ):ℚ) := by exact_mod_cast step_pos h
  linarith

private theorem step {a b : Grid} (h : (a.1-b.1)^2+(a.2-b.2)^2=1) :
    ∃ d : Dir, b = next a d := by
  let x := a.1-b.1
  let y := a.2-b.2
  change x^2+y^2=1 at h
  have small (u v : ℤ) (hh : u^2+v^2=1) : u= -1 ∨ u=0 ∨ u=1 := by
    by_cases lo : u ≤ -2
    · nlinarith only [hh,sq_nonneg v,mul_nonneg_of_nonpos_of_nonpos
        (show u+2≤0 by omega) (show u-2≤0 by omega)]
    by_cases hi : 2≤u
    · nlinarith only [hh,sq_nonneg v,mul_nonneg (show 0≤u-2 by omega) (show 0≤u+2 by omega)]
    omega
  obtain hx|hx|hx := small x y h <;> obtain hy|hy|hy := small y x (by linarith only [h]) <;>
    try (rw [hx,hy] at h; norm_num at h)
  all_goals dsimp only [x,y] at hx hy
  all_goals first
    | exact ⟨.east,Prod.ext (by dsimp [next]; omega) (by dsimp [next]; omega)⟩
    | exact ⟨.west,Prod.ext (by dsimp [next]; omega) (by dsimp [next]; omega)⟩
    | exact ⟨.north,Prod.ext (by dsimp [next]; omega) (by dsimp [next]; omega)⟩
    | exact ⟨.south,Prod.ext (by dsimp [next]; omega) (by dsimp [next]; omega)⟩

theorem contact {a b : Grid} (ab : a≠b) {x : Point} (onB : sq x (centre b)=1)
    (inA : sq x (centre a)≤1) :
    ∃ d : Dir, b=next a d ∧ x=shift (centre a) (unit d) ∧ sq x (centre a)=1 := by
  let u := centre a
  let v := centre b
  have identity : 2*sq x u+2*sq x v =
      sq u v+(2*x.1-u.1-v.1)^2+(2*x.2-u.2-v.2)^2 := by unfold VoronoiSegment.sq; ring
  have lb : 4≤sq u v := separated ab
  have ha : sq x u≤1 := inA
  have hb : sq x v=1 := onB
  have nx := sq_nonneg (2*x.1-u.1-v.1)
  have ny := sq_nonneg (2*x.2-u.2-v.2)
  have eq : sq u v=4 := by linarith
  have xx : 2*x.1-u.1-v.1=0 := sq_eq_zero_iff.mp (by linarith)
  have yy : 2*x.2-u.2-v.2=0 := sq_eq_zero_iff.mp (by linarith)
  have hi : (a.1-b.1)^2+(a.2-b.2)^2=1 := by
    have e : 4*((((a.1-b.1)^2+(a.2-b.2)^2:ℤ):ℚ))=4 := (distance_formula a b).symm.trans eq
    exact_mod_cast (show ((((a.1-b.1)^2+(a.2-b.2)^2:ℤ):ℚ))=1 by linarith)
  obtain ⟨d,hd⟩ := step hi
  refine ⟨d,hd,?_,show sq x u=1 by linarith⟩
  dsimp only [u,v] at xx yy
  rw [hd] at xx yy
  cases d <;> apply Prod.ext <;> simp [centre,shift,unit,next] at xx yy ⊢ <;> linarith

theorem exterior {a b : Grid} (ab : a≠b) {x : Point} (onB : sq x (centre b)=1) :
    1≤sq x (centre a) := by
  by_contra! h
  obtain ⟨_,_,_,eq⟩ := contact ab onB h.le
  linarith

end MostLikelyDelaunay.CellRealization
