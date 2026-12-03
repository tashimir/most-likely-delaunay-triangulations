-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.FaceHub
import MostLikelyDelaunay.RationalClearanceGridBits

namespace MostLikelyDelaunay.FaceHubBits

open GridCurves RationalClearance RationalClearanceBits FaceHub

private theorem enlarge {q : ℚ} {B D : ℕ} (h : bounded q B) (le : B ≤ D) : bounded q D :=
  h.trans (Nat.pow_le_pow_right (by decide) le)

private theorem nat_bound (n K : ℕ) (h : n ≤ 2^K) : bounded (n : ℚ) K := by
  simpa [bounded,height,Nat.one_le_pow] using
    (max_le h (Nat.one_le_pow K 2 (by decide)) : max n 1 ≤ 2^K)

theorem centroid_bound {a b c : Point} {B : ℕ}
    (ha : pointBound a B) (hb : pointBound b B) (hc : pointBound c B) :
    pointBound (centroid a b c) (3*B+4) := by
  have coord {x y z : ℚ} (hx : bounded x B) (hy : bounded y B) (hz : bounded z B) :
      bounded ((x+y+z)/3) (3*B+4) := by
    have total := divide (plus (plus hx hy) hz) (show bounded (3:ℚ) 2 by unfold bounded height; decide)
    simpa only [show (B+B+1+B+1+2)=3*B+4 by omega] using total
  exact ⟨coord ha.1 hb.1 hc.1,coord ha.2 hb.2 hc.2⟩

theorem radius_bound (p : Point) (gs : List Constraint) {P : ℕ}
    (dataBound : ∀ x ∈ inputs p gs, height x ≤ 2^P) :
    bounded (makeBox p gs).radius (10*P+5) := by
  let den := 16*(maxHeight (inputs p gs))^10
  have under := denominator_budget p gs P dataBound
  have bot := nat_bound den (10*P+5) under.le
  have one : bounded (1:ℚ) 0 := by unfold bounded height; decide
  have repr : (makeBox p gs).radius = 1/(den:ℚ) := by simp [makeBox,radius,den]
  rw [repr]
  simpa only [Nat.zero_add] using divide one bot

def indexBits (V C : Finset Point) := ((V.card+C.card^2)^3+2).log2+1

theorem choose_bound (V C : Finset Point) {a b c : Point} {B : ℕ}
    (ha : pointBound a B) (hb : pointBound b B) (hc : pointBound c B) :
    pointBound (choose V C a b c) (33*B+50+2*indexBits V C) := by
  let P := 3*B+4
  have cent := centroid_bound ha hb hc
  have coeff (u v : Point) (hu : pointBound u B) (hv : pointBound v B) :
      ∀ z ∈ data (.leftOf u v), bounded z B := by
    intro z hz
    simp only [data,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [hu.1,hu.2,hv.1,hv.2]
  have rad := radius_bound (centroid a b c) (sides a b c) (P:=P) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact cent.1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact cent.2
    obtain ⟨g,hg,hx⟩ := List.mem_flatMap.mp hx
    apply enlarge (B:=B) _ (by dsimp [P]; omega)
    simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    exacts [coeff _ _ ha hb _ hx,coeff _ _ hb hc _ hx,coeff _ _ hc ha _ hx])
  have indices : GenericPlacement.width (anchors V C)+1 ≤ 2^indexBits V C := by
    apply le_trans _ Nat.lt_log2_self.le
    change (anchors V C).card^3+1+1 ≤ (V.card+C.card^2)^3+2
    have card := Nat.pow_le_pow_left (FaceHub.anchor_count V C) 3
    omega
  have h := RationalClearanceGridBits.selected_bound (anchors V C) cent rad indices
  simpa only [choose,P,show 3*B+4+(10*(3*B+4)+5)+2*indexBits V C+1=33*B+50+2*indexBits V C by omega] using h

end MostLikelyDelaunay.FaceHubBits
