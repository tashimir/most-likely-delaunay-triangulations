-- Supports "Coordinates for the cycles and bridges" in the paper.
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Log

namespace MostLikelyDelaunay.BarOutline

abbrev Grid := ℤ × ℤ

abbrev Arm := ℤ × ℤ

structure Bar where
  left : ℤ
  right : ℤ
  level : ℤ
  down : List Arm
  up : List Arm
deriving DecidableEq

def detour (up : Bool) (h : ℤ) (a : Arm) : List Grid :=
  if up then [(a.1,h+10),(a.1,a.2),(a.1-20,a.2),(a.1-20,h+10)]
  else [(a.1,h-10),(a.1,a.2+2),(a.1+20,a.2+2),(a.1+20,h-10)]

def corners (b : Bar) : List Grid :=
  [(b.left-10,b.level-10)] ++ b.down.flatMap (detour false b.level) ++
  [(b.right+10,b.level-10),(b.right+10,b.level+10)] ++ b.up.flatMap (detour true b.level) ++
  [(b.left-10,b.level+10)]

def start (b : Bar) : Grid := (b.left-10,b.level-10)

def axis (a b : ℤ) : List ℤ :=
  (List.range (b-a).natAbs).map fun (i : ℕ) => if a≤b then a+(i:ℤ) else a-(i:ℤ)

def stroke (a b : Grid) : List Grid :=
  if a.1=b.1 then (axis a.2 b.2).map (fun y => (a.1,y))
  else (axis a.1 b.1).map (fun x => (x,a.2))

def trace (last : Grid) : List Grid → List Grid
  | [] => []
  | p::ps => stroke p (ps.headD last) ++ trace last ps

def boundary (b : Bar) := trace (start b) (corners b)

def InBox (B : ℕ) (p : Grid) : Prop :=
  -(B:ℤ) ≤ p.1 ∧ p.1 ≤ B ∧ -(B:ℤ) ≤ p.2 ∧ p.2 ≤ B

def InRange (B : ℕ) (a : ℤ) := -(B:ℤ)≤a ∧ a≤B

def Bounded (B : ℕ) (b : Bar) : Prop :=
  InRange B b.left ∧ InRange B b.right ∧ InRange B b.level ∧
  (∀ a∈b.down, InBox B a) ∧ (∀ a∈b.up, InBox B a)

theorem detour_count (up : Bool) (h : ℤ) (xs : List Arm) :
    (xs.flatMap (detour up h)).length=4*xs.length := by
  induction xs with
  | nil => rfl
  | cons z zs ih => cases up <;> simp_all [detour,Nat.mul_add]

theorem corners_count (b : Bar) : (corners b).length=4+4*(b.down.length+b.up.length) := by
  simp only [corners,List.length_append,detour_count,List.length_cons,List.length_nil]; omega

private theorem detour_box {a : Arm} {h : ℤ} {B : ℕ} (ha : InBox B a) (hh : InRange B h)
    {p : Grid} {up : Bool} (hp : p∈detour up h a) : InBox (B+20) p := by
  rcases ha with ⟨_,_,_,_⟩; rcases hh with ⟨_,_⟩
  cases up <;> simp only [detour,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hp <;>
    rcases hp with rfl|rfl|rfl|rfl <;> unfold InBox <;> push_cast <;> omega

theorem corners_box {b : Bar} {B : ℕ} (bound : Bounded B b) {p : Grid} (hp : p∈corners b) :
    InBox (B+20) p := by
  obtain ⟨⟨_,_⟩,⟨_,_⟩,hh,hd,hu⟩ := bound
  have ⟨_,_⟩ := hh
  simp only [corners,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at hp
  rcases hp with (((rfl | ⟨a,ha,hit⟩) | (rfl|rfl)) | ⟨a,ha,hit⟩) | rfl
  all_goals first | exact detour_box (hd a ha) hh hit | exact detour_box (hu a ha) hh hit |
    unfold InBox; push_cast; omega

theorem stroke_count {B : ℕ} {a b : Grid} (ha : InBox B a) (hb : InBox B b) :
    (stroke a b).length ≤ 2*B := by
  obtain ⟨_,_,_,_⟩ := ha; obtain ⟨_,_,_,_⟩ := hb
  unfold stroke; split <;> simp [axis] <;> omega

private theorem axis_inside {a b x : ℤ} (hx : x∈axis a b) :
    (a≤x ∧ x≤b) ∨ (b≤x ∧ x≤a) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have hi := List.mem_range.mp hi
  split <;> omega

theorem stroke_box {B : ℕ} {a b x : Grid} (ha : InBox B a) (hb : InBox B b) (hx : x∈stroke a b) :
    InBox B x := by
  obtain ⟨_,_,_,_⟩ := ha; obtain ⟨_,_,_,_⟩ := hb
  unfold stroke at hx; split at hx
  all_goals obtain ⟨_,hin,rfl⟩ := List.mem_map.mp hx; have := axis_inside hin; unfold InBox; dsimp; omega

private theorem head_box {B : ℕ} {last : Grid} {ps : List Grid}
    (hl : InBox B last) (hp : ∀ p∈ps, InBox B p) : InBox B (ps.headD last) := by
  cases ps with
  | nil => exact hl
  | cons p ps => exact hp p (by simp)

private theorem trace_bounds {B : ℕ} (last : Grid) (hl : InBox B last) (ps : List Grid)
    (hp : ∀ p∈ps, InBox B p) : (trace last ps).length ≤ ps.length*(2*B) ∧
    ∀ x∈trace last ps, InBox B x := by
  induction ps with
  | nil => simp [trace]
  | cons p ps ih =>
    have a := hp p (by simp)
    have tl (v) (hv : v∈ps) := hp v (.tail _ hv)
    have b := head_box hl tl
    obtain ⟨count,rest⟩ := ih tl
    constructor
    · simp only [trace,List.length_append,List.length_cons,Nat.add_mul,one_mul]
      have := stroke_count a b
      omega
    · intro x hx; rcases List.mem_append.mp hx with h|h
      · exact stroke_box a b h
      · exact rest _ h

theorem boundary_bounds {B : ℕ} {b : Bar} (hb : Bounded B b)
    (degree : b.down.length+b.up.length ≤ 3) :
    (boundary b).length ≤ 32*(B+20) ∧ ∀ x∈boundary b, InBox (B+20) x := by
  have start_mem : start b∈corners b := by simp [corners,start]
  have h := trace_bounds _ (corners_box hb start_mem) (corners b) (fun _ => corners_box hb)
  rw [corners_count] at h
  refine ⟨h.1.trans ?_, h.2⟩
  have m : 4+4*(b.down.length+b.up.length) ≤ 16 := by omega
  exact (Nat.mul_le_mul_right _ m).trans_eq (by omega)

def allCentres (bars : List Bar) (bridges : List Grid) := bars.flatMap boundary ++ bridges

theorem centre_count (bars : List Bar) (bridges : List Grid) {B : ℕ}
    (size : ∀ b∈bars, Bounded B b ∧ b.down.length+b.up.length ≤ 3) :
    (allCentres bars bridges).length ≤ bars.length*(32*(B+20))+bridges.length := by
  unfold allCentres; rw [List.length_append]
  apply Nat.add_le_add_right
  induction bars with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨h,d⟩ := size b (by simp)
    have one := (boundary_bounds h d).1
    have rest := ih (fun z hz => size z (.tail _ hz))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]; omega

theorem cubic_count (bars : List Bar) (bridges : List Grid) {c : ℕ}
    (size : ∀ b∈bars, Bounded (c*(bars.length+1)^2) b ∧ b.down.length+b.up.length ≤ 3)
    (edges : bridges.length ≤ 3*bars.length) :
    (allCentres bars bridges).length ≤ (32*c+643)*(bars.length+1)^3 := by
  have h := centre_count bars bridges size
  refine h.trans ?_
  nlinarith only [edges,Nat.zero_le c,Nat.zero_le bars.length,Nat.zero_le (c*bars.length),
    Nat.zero_le (c*bars.length^2),Nat.zero_le (bars.length^2),Nat.zero_le (bars.length^3)]

end MostLikelyDelaunay.BarOutline
