-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GridRawContactGeometry
import Mathlib.Algebra.Order.Floor.Ring

namespace MostLikelyDelaunay.Separate
open GridCurves VoronoiSegment

abbrev Family (k : ℕ) := Fin k → List Point
def join (xs : Family k) := (List.finRange k).flatMap xs
theorem mem_join {xs : Family k} {x : Point} : x∈join xs ↔ ∃ i,x∈xs i := by simp [join]

def radius (ps cs : Family k) : ℕ :=
  (join ps ++ join cs).foldr (fun x r => max ⌈|x.1|⌉₊ r) 0

private theorem radius_mem (xs : List Point) (p : Point) (hp : p∈xs) :
    |p.1| ≤ (xs.foldr (fun x r => max ⌈|x.1|⌉₊ r) 0 : ℕ) := by
  have : ⌈|p.1|⌉₊≤xs.foldr (fun x r => max ⌈|x.1|⌉₊ r) 0 := by
    induction xs with
    | nil => simp at hp
    | cons a s ih =>
      rcases List.mem_cons.mp hp with rfl|h
      · exact le_max_left ..
      · exact (ih h).trans (le_max_right ..)
  exact (Nat.le_ceil _).trans (by exact_mod_cast this)

theorem fits {ps cs : Family k} {p : Point} {i : Fin k} (h : p∈ps i ∨ p∈cs i) :
    |p.1|≤(radius ps cs:ℚ) := by
  apply radius_mem
  rcases h with h|h
  · exact List.mem_append_left _ (mem_join.mpr ⟨i,h⟩)
  · exact List.mem_append_right _ (mem_join.mpr ⟨i,h⟩)

def shift (r : ℕ) (i : Fin k) (p : Point) : Point := (p.1+(2*r+4:ℕ)*i.val,p.2)
def records (r : ℕ) (ps : Family k) := join (fun i => (ps i).map (shift r i))

theorem mem_records {ps : Family k} {x : Point} :
    x∈records r ps ↔ ∃ i, ∃ p∈ps i,shift r i p=x := by simp [records,mem_join]

theorem isometry (r : ℕ) (i : Fin k) (x y : Point) :
    sq (shift r i x) (shift r i y)=sq x y := by unfold VoronoiSegment.sq shift; dsimp only; ring

theorem injective (r : ℕ) (i : Fin k) : Function.Injective (shift r i) := by
  intro a b h
  apply Prod.ext
  · exact add_right_cancel (congrArg Prod.fst h)
  · exact (congrArg Prod.snd h : (shift r i a).2=(shift r i b).2)

private theorem spacing {r : ℕ} {i j : Fin k} (hij : i<j) {p q : Point}
    (hp : |p.1|≤(r:ℚ)) (hq : |q.1|≤(r:ℚ)) :
    4≤(shift r j q).1-(shift r i p).1 := by
  have ij : i.val+1≤j.val := hij
  have time := Nat.mul_le_mul_left (2*r+4) ij
  have exactTime : ((2*r+4:ℕ):ℚ)*(i.val+1)≤((2*r+4:ℕ):ℚ)*j.val := by exact_mod_cast time
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at exactTime
  dsimp only [shift]; push_cast
  linarith only [exactTime,(abs_le.mp hp).2,(abs_le.mp hq).1]

theorem separated {r : ℕ} {i j : Fin k} (ij : i≠j) {p q : Point}
    (hp : |p.1|≤(r:ℚ)) (hq : |q.1|≤(r:ℚ)) : 16≤sq (shift r i p) (shift r j q) := by
  rcases lt_or_gt_of_ne ij with lt|gt
  · have h:=spacing lt hp hq
    dsimp only [VoronoiSegment.sq]
    nlinarith only [h,sq_nonneg ((shift r j q).1-(shift r i p).1-4),sq_nonneg ((shift r i p).2-(shift r j q).2)]
  · have h:=spacing gt hq hp
    dsimp only [VoronoiSegment.sq]
    nlinarith only [h,sq_nonneg ((shift r i p).1-(shift r j q).1-4),sq_nonneg ((shift r i p).2-(shift r j q).2)]

theorem even (r : ℕ) (i : Fin k) (z : ℤ×ℤ) :
    shift r i (2*(z.1:ℚ),2*z.2) =
      (2*((z.1+((r:ℤ)+2)*i.val:ℤ):ℚ),2*(z.2:ℚ)) := by
  apply Prod.ext
  · dsimp [shift]; push_cast; ring
  · rfl

end MostLikelyDelaunay.Separate
