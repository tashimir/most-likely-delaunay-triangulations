-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.RationalClearanceBits

namespace MostLikelyDelaunay.RationalClearanceGridBits

open GridCurves RationalClearance RationalClearanceBits InsertionBox CompletionBoxes

private theorem nat_bound {n k : ℕ} (h : n≤2^k) : bounded (n:ℚ) k := by
  simpa only [bounded,height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,max_le_iff]
    using And.intro h (Nat.one_le_pow k 2 (by decide))

theorem coordinate_bound {a δ : ℚ} {A D K i k : ℕ} (ha : bounded a A)
    (hd : bounded δ D) (width : k+1≤2^K) (hi : i<k) :
    bounded (coord a δ k i) (A+D+2*K+1) := by
  have u := nat_bound (show i+1≤2^K by omega)
  have v := nat_bound width
  have h := plus ha (divide (times_bound hd u) v)
  simpa only [coord,Nat.cast_add,Nat.cast_one,show A+(D+K+K)+1=A+D+2*K+1 by omega] using h

theorem square_bound {p x : GridCurves.Point} {δ : ℚ} {A D K k : ℕ} (hp : pointBound p A)
    (hd : bounded δ D) (width : k+1≤2^K) (inside : x ∈ square p δ k) :
    pointBound x (A+D+2*K+1) := by
  obtain ⟨ix,iy⟩ := Finset.mem_product.mp inside
  obtain ⟨i,hi,xeq⟩ := Finset.mem_image.mp ix
  obtain ⟨j,hj,yeq⟩ := Finset.mem_image.mp iy
  exact ⟨xeq ▸ coordinate_bound hp.1 hd width (Finset.mem_range.mp hi),
         yeq ▸ coordinate_bound hp.2 hd width (Finset.mem_range.mp hj)⟩

theorem selected_bound (S : Finset GridCurves.Point) {p : GridCurves.Point} {δ : ℚ} {A D K : ℕ}
    (hp : pointBound p A) (hd : bounded δ D) (width : GenericPlacement.width S + 1≤2^K) :
    pointBound (GenericPlacement.select S p δ) (A+D+2*K+1) := by
  unfold GenericPlacement.select
  cases eq : (candidates p δ (GenericPlacement.width S)).find?
    (fun z => decide (RationalGridInsertion.Fresh S z)) with
  | none =>
    have widen : (2:ℕ)^A ≤ 2^(A+D+2*K+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨hp.1.trans widen,hp.2.trans widen⟩
  | some z =>
    apply square_bound hp hd width
    exact (mem_candidates ..).mp (List.mem_of_find?_eq_some eq)

theorem finished_bound (S : Finset GridCurves.Point) (bs : List Box) (A D K n : ℕ)
    (centre : ∀ b∈bs, pointBound b.centre A) (radii : ∀ b∈bs, bounded b.radius D)
    (sites : S.card+bs.length ≤ n) (width : n^3+2≤2^K) :
    ∀ x∈finish S bs, x∈S ∨ pointBound x (A+D+2*K+1) := by
  induction bs generalizing S with
  | nil => exact fun _ hx => Or.inl hx
  | cons b bs ih =>
    let z := GenericPlacement.select S b.centre b.radius
    have size : S.card ≤ n := by omega
    have kcap : GenericPlacement.width S+1≤2^K := by
      unfold GenericPlacement.width
      have h := Nat.pow_le_pow_left size 3
      omega
    have safe : pointBound z (A+D+2*K+1) := selected_bound S (centre b (.head ..)) (radii b (.head ..)) kcap
    have upcoming : (insert z S).card+bs.length≤n := by
      have c := Finset.card_insert_le z S
      simp only [List.length_cons] at sites
      omega
    intro x hx
    rcases ih (insert z S) (fun b hb => centre b (.tail _ hb)) (fun b hb => radii b (.tail _ hb))
      upcoming x hx with old | good
    · rcases Finset.mem_insert.mp old with rfl | old
      · exact Or.inr safe
      · exact Or.inl old
    · exact Or.inr good

theorem all_points_bound (S : Finset GridCurves.Point) (bs : List Box) (A D K n : ℕ)
    (initial : ∀ p∈S, pointBound p (A+D+2*K+1))
    (centre : ∀ b∈bs, pointBound b.centre A) (radii : ∀ b∈bs, bounded b.radius D)
    (sites : S.card+bs.length ≤ n) (width : n^3+2≤2^K) :
    ∀ x∈finish S bs, pointBound x (A+D+2*K+1) := by
  intro x hx
  exact (finished_bound S bs A D K n centre radii sites width x hx).elim (initial x) id

end MostLikelyDelaunay.RationalClearanceGridBits
