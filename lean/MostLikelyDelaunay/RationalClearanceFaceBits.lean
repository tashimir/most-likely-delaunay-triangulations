-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.RationalClearanceBits
import MostLikelyDelaunay.FaceRay

namespace MostLikelyDelaunay.RationalClearanceFaceBits

open GridCurves RationalClearance RationalClearanceBits VoronoiSegment FaceRay

private theorem mono {q : ℚ} {b k : ℕ} (h : bounded q b) (le : b≤k) : bounded q k :=
  h.trans (Nat.pow_le_pow_right (by decide) le)

private theorem one : bounded 1 0 := by unfold bounded; decide

private theorem abs_bound {x : ℚ} {B : ℕ} (h : bounded x B) : bounded |x| B := by
  rcases le_total 0 x with pos | neg
  · rwa [abs_of_nonneg pos]
  · simpa only [abs_of_nonpos neg,bounded,height,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,Int.natAbs_neg] using h

theorem radius_bound (cs : List Point) {v : Point} {B : ℕ} (hv : pointBound v B)
    (ds : ∀ d∈cs, pointBound d B) :
    bounded (makeBox v (guards cs)).radius (10*B+5) := by
  have cap : ∀ z ∈ inputs v (guards cs), height z≤2^B := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hv.1
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hv.2
    obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hg
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (ds d hd).1
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (ds d hd).2
    obtain rfl := List.mem_singleton.mp mem
    exact mono one (Nat.zero_le B)
  let H := maxHeight (inputs v (guards cs))
  let D := 16*H^10
  have den : D < 2^(10*B+5) := denominator_budget v (guards cs) B cap
  have natBound : bounded (D:ℚ) (10*B+5) := by
    simpa only [bounded,height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,max_le_iff]
      using And.intro den.le (Nat.one_le_pow (10*B+5) 2 (by decide))
  have repr : (makeBox v (guards cs)).radius = (1:ℚ)/(D:ℚ) := by
    simp [D,H,makeBox,radius]
  rw [repr]
  simpa only [Nat.zero_add] using divide one natBound

theorem step_bound (cs : List Point) {h v : Point} {B : ℕ} (hh : pointBound h B)
    (hv : pointBound v B) (ds : ∀ d∈cs, pointBound d B) : bounded (step cs h v) (14*B+10) := by
  have diffs := plus (abs_bound (minus hv.1 hh.1)) (abs_bound (minus hv.2 hh.2))
  have D := times_bound (by unfold bounded; decide : bounded 2 1) (plus diffs one)
  have frac := divide (radius_bound cs hv ds) D
  unfold step
  rcases min_choice (1/2:ℚ) _ with left | right
  · rw [left]
    exact mono (divide one (by unfold bounded; decide : bounded 2 1)) (by omega)
  · rw [right]
    simpa only [show 10*B+5+(1+(B+B+1+(B+B+1)+1+0+1))=14*B+10 by omega] using frac

theorem time_bound (cs : List Point) {c h v : Point} {B : ℕ} (hc : pointBound c B)
    (hh : pointBound h B) (hv : pointBound v B) (ds : ∀ d∈cs, pointBound d B) :
    bounded (time cs c h v) (48*B+34) := by
  dsimp only [time]
  split_ifs
  · exact first_bound _ hc hh hv (fun d hd => ds d (List.mem_toFinset.mp hd))
  · exact mono (minus one (step_bound cs hh hv ds)) (by omega)

theorem interior_witness_bits (cs : List Point) {c h v : Point} {B : ℕ} (hc : pointBound c B)
    (hh : pointBound h B) (hv : pointBound v B) (ds : ∀ d∈cs, pointBound d B) :
    let x := along h v (time cs c h v)
    pointBound x (51*B+36) ∧ digits x.1.num.natAbs ≤ 51*B+37 ∧ digits x.1.den ≤ 51*B+37 ∧
    digits x.2.num.natAbs ≤ 51*B+37 ∧ digits x.2.den ≤ 51*B+37 := by
  have ht := time_bound cs hc hh hv ds
  have h := along_bound hh hv ht
  rw [show 3*B+(48*B+34)+2=51*B+36 by omega] at h
  exact ⟨h,(binary_digits h.1).1,(binary_digits h.1).2,binary_digits h.2⟩

theorem interior_box_bits (cs : List Point) {c h v : Point} (gs : List Constraint) {B : ℕ}
    (hc : pointBound c B) (hh : pointBound h B) (hv : pointBound v B)
    (ds : ∀ d∈cs, pointBound d B) (coeff : ∀ g∈gs, ∀ z∈data g, bounded z B) :
    let x := along h v (time cs c h v)
    digits (16*(maxHeight (inputs x gs))^10) ≤ 510*B+365 := by
  have h := box_bits gs (interior_witness_bits cs hc hh hv ds).1 (by omega) coeff
  simpa only [show 10*(51*B+36)+5=510*B+365 by omega] using h

end MostLikelyDelaunay.RationalClearanceFaceBits
