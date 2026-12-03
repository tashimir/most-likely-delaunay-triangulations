-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullRoundCap

namespace MostLikelyDelaunay.HullRoundScore
open MeasureTheory ProbabilityTheory Set IncirclePolynomial
open HullAntiConcentration HullCapIntegral HullGaussianRegion
open HullEdgePolynomial HullGeometry HullSupport HullScoreTransfer
open HullCalibration HullBridgeFrame HullBridge HullRoundShift
open HullRoundCap

private noncomputable def ideal (m : ℕ) (s d : Fin m → ℝ) : Fin m → Point :=
  fun i => middle m i+(s i*d i)•outward m i

private theorem phi_quarter {x : ℝ} (hx : |x| ≤ 1/4) : 1/4 ≤ NormalCDF.phi x := by
  have L := NormalCDF.lipschitz x 0
  rw [NormalCDF.at_zero, sub_zero] at L
  linarith [(abs_le.mp L).1]

private theorem coords_of_sq {x y δ : ℝ} (hδ : 0 ≤ δ) (h : x^2 + y^2 ≤ δ^2) :
    |x| ≤ δ ∧ |y| ≤ δ := by
  have hx : x^2 ≤ δ^2 := by nlinarith [sq_nonneg y]
  have hy : y^2 ≤ δ^2 := by nlinarith [sq_nonneg x]
  have ax := Real.sqrt_le_sqrt hx
  have ay := Real.sqrt_le_sqrt hy
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hδ] at ax ay
  exact ⟨ax, ay⟩

theorem rounded_candidate {m : ℕ} (cen cen' : Fin m → Point) (s d : Fin m → ℝ)
    (positive : ∀ i, 0 < s i) (hcen : ∀ i, cen i = middle m i + (s i * d i) • outward m i)
    (o : Point) (i : Fin m) (hd : |d i| ≤ 1/4) {δ : ℝ} (hδ : 0 ≤ δ) (δ1 : δ ≤ 1)
    (close : ((cen' i).1 - (cen i).1)^2 + ((cen' i).2 - (cen i).2)^2 ≤ (s i * δ)^2) :
    |crossingProb cen' s i - NormalCDF.phi (d i)| ≤ δ ∧
    |capMean cen' s o i - capMean cen s o i| ≤ 8 * δ := by
  have pc := polygon_crossing cen s d positive hcen i
  have q4 := phi_quarter hd
  have hp : 0 < crossingProb cen s i := by rw [pc]; linarith
  have sp := positive i
  have mv := centre_move cen cen' s o i sp hp (mul_nonneg sp.le hδ)
    (mul_le_of_le_one_right sp.le δ1) close
  rw [mul_div_cancel_left₀ δ sp.ne', pc] at mv
  refine ⟨mv.1, mv.2.trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hδ (sub_nonneg.mpr q4)]

theorem rounded_score {m : ℕ} (hm : 0<m) (a : Fin m→ℕ) (cen' : Fin m→Point) (s d : Fin m→ℝ)
    (positive : ∀ i,0<s i) {δ : ℝ} (hδ : 0≤δ) (δ1 : δ≤1)
    (close : ∀ i,((cen' i).1-(middle m i+(s i*d i)•outward m i).1)^2+
      ((cen' i).2-(middle m i+(s i*d i)•outward m i).2)^2≤(s i*δ)^2) (o : Point)
    (F : Fin m→Frame) (hF : ∀ i,Describes (F i) (lower m i) (lower m (i.val+1)) o)
    (shift : ∀ i,(F i).shift=d i) (hd : ∀ i,|d i|≤1/4) {c ℓ β : ℝ} (hℓ : 0≤ℓ) (hβ : 0≤β)
    (small : ℓ*HullDecoding.weight a Finset.univ≤1/8)
    (pe : ∀ i,|NormalCDF.phi (d i)-opening c ℓ a i|≤β)
    (we : ∀ i,|HullTuningScales.weight (F i) (s i)-ℓ*(a i:ℝ)|≤β)
    (q : ℕ) (hq : 0<q) (conf : ∀ i,s i*(|d i|+δ+(q+2:ℝ))≤1/(m+1:ℝ)) (S : Finset (Fin m)) :
    let B := standardPair.real {y | o+y∈core m}
    let P := ((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
      (labelEvent (HullFixedLabels.pos m) cen' s o S)
    |P-(∏ i,(1-opening c ℓ a i))*HullScore.score B c (ℓ*HullDecoding.weight a S)|≤
      (m+2:ℝ)*((m:ℝ)/2^q)+3*m*(β+8*δ) := by
  have hcen : ∀ i,ideal m s d i=middle m i+(s i*d i)•outward m i := fun _ => rfl
  have pe' (i : Fin m) : |crossingProb cen' s i-opening c ℓ a i|≤β+8*δ := by
    have h := (rounded_candidate (ideal m s d) cen' s d positive hcen o i (hd i) hδ δ1 (close i)).1
    have t := abs_sub_le (crossingProb cen' s i) (NormalCDF.phi (d i)) (opening c ℓ a i)
    linarith [pe i]
  have we' (i : Fin m) : |capMean cen' s o i-ℓ*(a i:ℝ)|≤β+8*δ := by
    have h := (rounded_candidate (ideal m s d) cen' s d positive hcen o i (hd i) hδ δ1 (close i)).2
    have w := polygon_cap_mean (ideal m s d) s d positive hcen o i (F i) (hF i) (shift i)
    have t := abs_sub_le (capMean cen' s o i) (capMean (ideal m s d) s o i) (ℓ*(a i:ℝ))
    rw [w] at h t
    linarith [we i]
  have dev (i : Fin m) : |(cen' i).1-(middle m i).1|≤s i*(|d i|+δ) ∧
      |(cen' i).2-(middle m i).2|≤s i*(|d i|+δ) := by
    obtain ⟨c1,c2⟩ := coords_of_sq (mul_nonneg (positive i).le hδ) (close i)
    have d1 : |(middle m i+(s i*d i)•outward m i).1-(middle m i).1|≤s i*|d i| :=
      (displacement positive hcen i).1
    have d2 : |(middle m i+(s i*d i)•outward m i).2-(middle m i).2|≤s i*|d i| :=
      (displacement positive hcen i).2
    have t1 := abs_sub_le (cen' i).1 (middle m i+(s i*d i)•outward m i).1 (middle m i).1
    have t2 := abs_sub_le (cen' i).2 (middle m i+(s i*d i)•outward m i).2 (middle m i).2
    constructor <;> linarith
  have one : 1/(m+1:ℝ)≤1 :=
    (div_le_one (by positivity)).2 (by linarith [show (0:ℝ)≤m by positivity])
  have hx (i : Fin m) : |(cen' i).1-(middle m i).1| + |s i| * (q+2:ℝ)≤1/(m+1:ℝ) := by
    have k := conf i
    rw [mul_add] at k
    rw [abs_of_pos (positive i)]
    linarith [(dev i).1]
  have hy (i : Fin m) : |(cen' i).2-(middle m i).2| + |s i| * (q+2:ℝ)≤1 := by
    have k := conf i
    rw [mul_add] at k
    rw [abs_of_pos (positive i)]
    linarith [(dev i).2]
  exact fixed_score hm a cen' s positive o hℓ (by linarith) small pe' we' q hq hx hy S

theorem rounded_polygon_score {m : ℕ} (hm : 0<m) (a : Fin m→ℕ) (cen' : Fin m→Point)
    (s : Fin m→ℝ) (d : Fin m→ℚ) (positive : ∀ i,0<s i) {δ : ℝ} (hδ : 0≤δ) (δ1 : δ≤1)
    (close : ∀ i,((cen' i).1-(middle m i+(s i*d i)•outward m i).1)^2+
      ((cen' i).2-(middle m i+(s i*d i)•outward m i).2)^2≤(s i*δ)^2)
    (hd : ∀ i,|(d i:ℝ)|≤1/4) (o : ℚ×ℚ) {c ℓ β : ℝ} (hℓ : 0≤ℓ) (hβ : 0≤β)
    (small : ℓ*HullDecoding.weight a Finset.univ≤1/8)
    (pe : ∀ i,|NormalCDF.phi (d i)-opening c ℓ a i|≤β)
    (we : ∀ i : Fin m,|HullTuningScales.weight
      (frame (polygonEdge m i o (d i)) (Real.sqrt (polygonSquare m i))) (s i)-ℓ*(a i:ℝ)|≤β)
    (q : ℕ) (hq : 0<q) (conf : ∀ i,s i*(|(d i:ℝ)|+δ+(q+2:ℝ))≤1/(m+1:ℝ)) (S : Finset (Fin m)) :
    let B := standardPair.real {y | ((o.1:ℝ),(o.2:ℝ))+y∈core m}
    let P := ((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
      (labelEvent (HullFixedLabels.pos m) cen' s ((o.1:ℝ),(o.2:ℝ)) S)
    |P-(∏ i,(1-opening c ℓ a i))*HullScore.score B c (ℓ*HullDecoding.weight a S)|≤
      (m+2:ℝ)*((m:ℝ)/2^q)+3*m*(β+8*δ) :=
  rounded_score hm a cen' s (fun i => (d i:ℝ)) positive hδ δ1 close _
    (fun i => frame (polygonEdge m i o (d i)) (Real.sqrt (polygonSquare m i)))
    (fun i => polygon_edge_describes m i o (d i)) (fun _ => rfl) hd hℓ hβ small pe we q hq conf S

end MostLikelyDelaunay.HullRoundScore
