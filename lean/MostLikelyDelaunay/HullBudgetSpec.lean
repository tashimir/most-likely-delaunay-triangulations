-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullBudget
import MostLikelyDelaunay.HullRoundScore
import MostLikelyDelaunay.HullSpec

namespace MostLikelyDelaunay.HullBudgetSpec
open MeasureTheory ProbabilityTheory Set IncirclePolynomial
open HullAntiConcentration HullGaussianRegion HullFixedLabels
open HullGeometry HullSupport HullCalibration HullEdgePolynomial
open HullBridge HullBridgeFrame HullBudgetParams HullBudgetFrame
open HullBudgetJitter HullBudget HullSpec

theorem edgeQ_eq (m i : ℕ) (d : ℚ) : edgeQ m i d = polygonEdge m i (probe m) d := by
  simp only [edgeQ,polygonEdge,middleQ,lowerQ,probeCentreQ,probe]
  congr 1 <;> push_cast <;> ring

theorem edgeSq_eq' (m i : ℕ) : edgeSq m i = polygonSquare m i := rfl

theorem normal_eq (m i : ℕ) : normalR m i = outward m i := by
  have hF := describes_normal (polygon_edge_describes m i (probe m) 0)
  have n0 : (0:ℝ) < polygonSquare m i := by exact_mod_cast square_pos m i
  have r0 : 0 < Real.sqrt (polygonSquare m i) := Real.sqrt_pos.mpr n0
  have rr : Real.sqrt (polygonSquare m i)*Real.sqrt (polygonSquare m i) = polygonSquare m i :=
    Real.mul_self_sqrt n0.le
  have hD : ((D (polygonEdge m i (probe m) 0):ℚ):ℝ) = polygonSquare m i := by
    rw [polygon_square]; norm_cast
  unfold outward
  rw [← hF]
  unfold normalR
  rw [edgeQ_eq,edgeSq_eq']
  simp only [frame,Rat.cast_div,Rat.cast_neg,hD]
  ext
  · change _ = Real.sqrt _*(_/_)
    rw [eq_comm,mul_div_assoc',div_eq_div_iff n0.ne' r0.ne']
    linear_combination ((polygonEdge m i (probe m) 0).dy:ℝ)*rr
  · change _ = Real.sqrt _*(_/_)
    rw [eq_comm,mul_div_assoc',← neg_div,div_eq_div_iff n0.ne' r0.ne']
    linear_combination (-((polygonEdge m i (probe m) 0).dx:ℝ))*rr

theorem probeMass_eq (m : ℕ) : probeMass m = mass m := by
  have h : castP (probeCentreQ m) = ((10*(m:ℝ),10*(m:ℝ)^2):Point) := by
    simp [castP,probeCentreQ]
  unfold probeMass mass
  rw [h]

theorem weight_getD (a : List ℕ) {n : ℕ} (hn : n = a.length) :
    HullDecoding.weight (fun j : Fin n => a.getD j 0) Finset.univ = a.sum := by
  subst hn
  unfold HullDecoding.weight
  rw [Fin.sum_univ_eq_sum_range (fun j => a.getD j 0) a.length]
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Finset.sum_range_succ',List.sum_cons]
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih]
    ring

private theorem coords_of_sq {x y δ : ℝ} (hδ : 0 ≤ δ) (h : x^2+y^2 ≤ δ^2) :
    |x| ≤ δ ∧ |y| ≤ δ := by
  have hx : x^2 ≤ δ^2 := by nlinarith [sq_nonneg y]
  have hy : y^2 ≤ δ^2 := by nlinarith [sq_nonneg x]
  have ax := Real.sqrt_le_sqrt hx
  have ay := Real.sqrt_le_sqrt hy
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq hδ] at ax ay
  exact ⟨ax,ay⟩

section
variable {a : List ℕ} {T : ℕ} {I : HullInstance}

theorem spec_beta (spec : HullInstanceSpec a T I) : (I.beta:ℝ) = beta I.m a.sum := by
  have h := betaQ_cast I.U I.m a.sum
  rw [← spec.beta,spec.budgetU] at h
  exact h

theorem spec_lambda (spec : HullInstanceSpec a T I) : (I.lambda:ℝ) = lam I.m a.sum := by
  have hk : I.k = k I.m a.sum := by rw [spec.budgetK,spec.budgetU]; rfl
  unfold HullInstance.lambda lam
  rw [hk]
  simp

theorem spec_label_bounds (spec : HullInstanceSpec a T I) (hm : 0 < I.m) (hT : T ≤ a.sum)
    (hV : 20*(I.m+1)^2 ≤ I.jitterBox) :
    HullLabelDecoder.Bounds (fun j : Fin I.m => a.getD j 0) T
      (fun S => target (A:=Anchor I.m) S)
      (prob (centres (fun i : Fin I.m => castP (I.centre i)) (centre I.m))
        (jittered (fun i : Fin I.m => (I.scale i:ℝ)) (I.tau:ℝ)))
      (mass I.m) (lam I.m a.sum) (openingProduct (fun j : Fin I.m => a.getD j 0) a.sum T) := by
  have hb := spec_beta spec
  have hl := spec_lambda spec
  have bp := beta_pos I.m a.sum
  have Npos : (0:ℝ) < N I.m := by unfold N; positivity
  have N1 : (1:ℝ) ≤ N I.m := by unfold N; norm_cast; omega
  have hδ : 0 ≤ beta I.m a.sum/(N I.m:ℝ) := div_nonneg bp.le Npos.le
  have δβ : beta I.m a.sum/(N I.m:ℝ) ≤ beta I.m a.sum := div_le_self bp.le N1
  have b4 : beta I.m a.sum ≤ 1/4 := by
    have h1 := beta_le I.m a.sum
    have h2 : (1:ℝ)/2^I.m/2^16 ≤ 1/4 := by
      rw [div_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1:ℝ) ≤ 2^I.m := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  have hA : HullDecoding.weight (fun j : Fin I.m => a.getD j 0) Finset.univ ≤ a.sum :=
    (weight_getD a spec.items).le
  have positive (i : Fin I.m) : 0 < (I.scale i:ℝ) := by exact_mod_cast spec.scale_pos i i.isLt
  have cap (i : Fin I.m) :
      (I.scale i:ℝ) ≤ ((HullScaleBudget.limit (U I.m) I.m a.sum:ℚ):ℝ) := by
    have h := spec.scale_le i i.isLt
    rw [spec.budgetU] at h
    exact_mod_cast h
  have shift (i : Fin I.m) : |(I.shift i:ℝ)| ≤ 1/4 := spec.shift_small i i.isLt
  have pe (i : Fin I.m) : |NormalCDF.phi (I.shift i)-
      opening (mass I.m+lam I.m a.sum*T)⁻¹ (lam I.m a.sum) (fun j : Fin I.m => a.getD j 0) i| ≤
        beta I.m a.sum := by
    have h := spec.opening_close i i.isLt
    rw [probeMass_eq,hl,hb] at h
    exact h
  have we (i : Fin I.m) : |HullTuningScales.weight
      (frame (polygonEdge I.m i (probe I.m) (I.shift i)) (Real.sqrt (polygonSquare I.m i)))
        (I.scale i)-lam I.m a.sum*((a.getD i 0:ℕ):ℝ)| ≤ beta I.m a.sum := by
    have h := spec.cap_close i i.isLt
    rw [edgeQ_eq,hl,hb] at h
    exact h
  have close (i : Fin I.m) :
      ((castP (I.centre i)).1-(middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•outward I.m i).1)^2+
      ((castP (I.centre i)).2-(middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•outward I.m i).2)^2 ≤
        ((I.scale i:ℝ)*(beta I.m a.sum/(N I.m:ℝ)))^2 := by
    have h := spec.rounding i i.isLt
    unfold HullInstance.idealCentre at h
    rw [normal_eq,hb] at h
    exact le_of_le_of_eq h (by rw [mul_div_assoc]; rfl)
  have conf (i : Fin I.m) : (I.scale i:ℝ)*(|(I.shift i:ℝ)|+beta I.m a.sum/(N I.m:ℝ)+
      ((q1 I.m a.sum:ℝ)+2)) ≤ 1/((I.m:ℝ)+1) :=
    (mul_le_mul_of_nonneg_left (by linarith [shift i]) (positive i).le).trans
      (scale_room (q1_le I.m a.sum) (positive i).le (cap i))
  have near (i : Fin I.m) :
      |(castP (I.centre i)).1-(middle I.m i).1| ≤ (I.scale i:ℝ)/2 ∧
      |(castP (I.centre i)).2-(middle I.m i).2| ≤ (I.scale i:ℝ)/2 := by
    obtain ⟨c1,c2⟩ := coords_of_sq (mul_nonneg (positive i).le hδ) (close i)
    obtain ⟨d1,d2⟩ := displacement
      (cen := fun i : Fin I.m => middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•outward I.m i)
      (s := fun i : Fin I.m => (I.scale i:ℝ)) (d := fun i : Fin I.m => (I.shift i:ℝ))
      positive (fun _ => rfl) i
    have t1 := abs_sub_le (castP (I.centre i)).1
      (middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•outward I.m i).1 (middle I.m i).1
    have t2 := abs_sub_le (castP (I.centre i)).2
      (middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•outward I.m i).2 (middle I.m i).2
    have q := mul_le_mul_of_nonneg_left (shift i) (positive i).le
    have r := mul_le_mul_of_nonneg_left (show beta I.m a.sum/(N I.m:ℝ) ≤ 1/4 by linarith)
      (positive i).le
    constructor <;> linarith
  have he : 24*(I.m:ℝ)*(beta I.m a.sum/(N I.m:ℝ))+beta I.m a.sum ≤
      2^10*(N I.m:ℝ)^2*beta I.m a.sum := by
    have hN : (N I.m:ℝ) = 2*I.m+4 := by unfold N; push_cast; ring
    have h1 : 24*(I.m:ℝ)*(beta I.m a.sum/(N I.m:ℝ)) ≤ 12*beta I.m a.sum := by
      rw [show 24*(I.m:ℝ)*(beta I.m a.sum/(N I.m:ℝ)) = 24*(I.m:ℝ)*beta I.m a.sum/(N I.m:ℝ) by
        ring,div_le_iff₀ Npos,hN]
      have : (0:ℝ) ≤ I.m := Nat.cast_nonneg _
      nlinarith
    have h2 : (1:ℝ) ≤ (N I.m:ℝ)^2 := one_le_pow₀ N1
    nlinarith
  have fixed (S : Finset (Fin I.m)) :
      |((Measure.pi (fun _ : Fin I.m => standardPair)).prod standardPair).real
          (labelEvent (pos I.m) (fun i : Fin I.m => castP (I.centre i))
            (fun i : Fin I.m => (I.scale i:ℝ)) (centre I.m) S)-
        openingProduct (fun j : Fin I.m => a.getD j 0) a.sum T*
          HullScore.score (mass I.m) (mass I.m+lam I.m a.sum*T)⁻¹
            (lam I.m a.sum*HullDecoding.weight (fun j : Fin I.m => a.getD j 0) S)| ≤
        (I.m+2:ℝ)*((I.m:ℝ)/2^q1 I.m a.sum)+3*I.m*beta I.m a.sum+
          24*(I.m:ℝ)*(beta I.m a.sum/(N I.m:ℝ)) := by
    have h := HullRoundScore.rounded_polygon_score hm (fun j : Fin I.m => a.getD j 0)
      (fun i : Fin I.m => castP (I.centre i)) (fun i : Fin I.m => (I.scale i:ℝ))
      (fun i : Fin I.m => I.shift i) positive hδ (by linarith) close shift (probe I.m)
      (lam_pos _ _).le bp.le (lam_mul_le hA) pe we (q1 I.m a.sum) (q1_pos _ _) conf S
    simp only [probe_cast] at h
    exact h.trans_eq (by ring)
  rw [spec.tau]
  exact label_bounds hm (fun j : Fin I.m => a.getD j 0) hA hT (fun i : Fin I.m => (I.scale i:ℝ))
    (fun i : Fin I.m => castP (I.centre i)) positive cap near he fixed I.jitterBox I.jitterScale
    I.jitterError hV (fun i => spec.tau_scale.2 i i.isLt) (by rw [← hb]; exact spec.tau_error)

end

end MostLikelyDelaunay.HullBudgetSpec
