-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullBudgetParams
import MostLikelyDelaunay.HullBridge
import MostLikelyDelaunay.HullNoncanonical

namespace MostLikelyDelaunay.HullBudgetFrame
open MeasureTheory ProbabilityTheory IncirclePolynomial
open HullEdgePolynomial HullCapIntegral HullAntiConcentration
open HullGeometry HullSupport HullGaussianRegion HullFixedLabels
open HullBridge HullBudgetParams

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

def probe (m : ℕ) : ℚ×ℚ := (10*m,10*(m:ℚ)^2)

theorem probe_cast (m : ℕ) :
    ((((probe m).1:ℝ),((probe m).2:ℝ)):Point) = ((10*(m:ℝ),10*(m:ℝ)^2):Point) := by
  simp [probe]

theorem square_pos (m i : ℕ) : 0 < polygonSquare m i := by
  unfold polygonSquare; positivity

theorem square_le {m i : ℕ} (hi : i < m) : (polygonSquare m i:ℝ) ≤ (U m:ℝ)^2 := by
  have hz : ((((2*i+1:ℤ)-m).natAbs:ℕ):ℤ) ≤ m := by
    rw [Int.natCast_natAbs]; exact abs_le.mpr ⟨by omega,by omega⟩
  have h : ((2*i+1:ℤ)-m).natAbs ≤ m := by exact_mod_cast hz
  have h' : (polygonSquare m i:ℝ) ≤ 400+400*(m:ℝ)^2 := by
    have : polygonSquare m i ≤ 400+400*m^2 := by
      unfold polygonSquare
      have := Nat.pow_le_pow_left h 2
      omega
    exact_mod_cast this
  rw [U_cast]
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (1:ℝ) ≤ ((m:ℝ)+1)^2 := by nlinarith
  have h2 : ((m:ℝ)+1)^2 ≤ (((m:ℝ)+1)^2)^2 := by nlinarith
  calc (polygonSquare m i:ℝ) ≤ 400+400*(m:ℝ)^2 := h'
    _ ≤ 10000*((m:ℝ)+1)^2 := by nlinarith
    _ ≤ 10000*(((m:ℝ)+1)^2)^2 := by linarith
    _ = (100*((m:ℝ)+1)^2)^2 := by ring

private theorem unit_bounds {x y : ℝ} (h : x^2+y^2=1) : |x|≤1 ∧ |y|≤1 :=
  ⟨(sq_le_one_iff_abs_le_one x).mp (by nlinarith [sq_nonneg y]),
   (sq_le_one_iff_abs_le_one y).mp (by nlinarith [sq_nonneg x])⟩

theorem frame_bounds {m i : ℕ} (hi : i < m) {d : ℚ} (hd : |(d:ℝ)| ≤ 1) :
    Bounds (frame (polygonEdge m i (probe m) d) (Real.sqrt (polygonSquare m i))) (U m) := by
  have desc := polygon_edge_describes m i (probe m) d
  obtain ⟨t1,t2⟩ := unit_bounds desc.unit
  have turn := desc.turn
  have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have a1 : 0 ≤ (i:ℝ)*(m-i) := mul_nonneg i0 (by linarith)
  have a2 : (i:ℝ)*(m-i) ≤ m*m := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have b1 : 0 ≤ ((i:ℝ)+1)*(m-(i+1)) := mul_nonneg (by linarith) (by linarith)
  have b2 : ((i:ℝ)+1)*(m-(i+1)) ≤ m*m :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨?_,?_,t1,t2,?_,?_,?_,?_,hd⟩
  · change |((10*(2*i+1)-(probe m).1:ℚ):ℝ)| ≤ U m
    rw [U_cast]; simp only [probe]; push_cast
    rw [abs_le]; constructor <;> nlinarith
  · change |((10*((i:ℚ)*(i-m)+(i+1)*(i+1-m))-(probe m).2:ℚ):ℝ)| ≤ U m
    rw [U_cast]; simp only [probe]; push_cast
    rw [abs_le]; constructor <;> nlinarith
  · rw [turn]; exact t2
  · rw [turn]; change |-_| ≤ 1; rw [abs_neg]; exact t1
  · change |Real.sqrt (polygonSquare m i)| ≤ U m
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (square_le hi)).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  · change |((0:ℚ):ℝ)| ≤ 1
    simp

theorem target_eq (m A a : ℕ) :
    (HullScaleBudget.target (U m) m A a:ℝ) = lam m A*a := by
  simp only [HullScaleBudget.target, lam, k]
  push_cast
  ring

def scale (m A i a : ℕ) (d : ℚ) : ℚ :=
  HullItemScale.result (polygonEdge m i (probe m) d) (polygonSquare m i) (U m) m A a

theorem calibrated {m i : ℕ} (hi : i < m) {d : ℚ} (hd : |(d:ℝ)| ≤ 1/4) {A a : ℕ} (ha : a ≤ A) :
    0 < scale m A i a d ∧ scale m A i a d ≤ HullScaleBudget.limit (U m) m A ∧
    RationalClearanceBits.bounded (scale m A i a d)
      (HullItemScale.bits (U m) m A+(q1 m A+(U m).size+1)+(q1 m A+(U m).size+1)) ∧
    |HullTuningScales.weight
        (frame (polygonEdge m i (probe m) d) (Real.sqrt (polygonSquare m i))) (scale m A i a d)-
      lam m A*a| ≤ beta m A := by
  obtain ⟨p,l,b,err⟩ := HullItemScale.calibrate (polygonEdge m i (probe m) d)
    (U_large m) ha (polygon_square m i (probe m) d) (square_pos m i)
    (frame_bounds hi (hd.trans (by norm_num))) hd
  refine ⟨p,l,b,?_⟩
  rw [← target_eq]
  exact err

noncomputable def mass (m : ℕ) : ℝ :=
  standardPair.real {y : Point | ((10*(m:ℝ),10*(m:ℝ)^2):Point)+y ∈ core m}

theorem mass_bounds {m : ℕ} (hm : 0 < m) : 7/8 ≤ mass m ∧ mass m ≤ 1 := by
  have h := HullProbe.core_probability m hm
  have small : (1:ℝ)/2^(m+5) ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (8:ℝ) = 2^3 := by norm_num
      _ ≤ 2^(m+5) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨?_,measureReal_le_one⟩
  change 1-1/(2:ℝ)^(m+5) ≤ mass m at h
  linarith

theorem fixed_canonical {m : ℕ} (hm : 0<m) (a : Fin m→ℕ) {A : ℕ}
    (hA : HullDecoding.weight a Finset.univ ≤ A) (d : Fin m→ℚ) (s : Fin m→ℝ)
    (cen : Fin m→Point) (hcen : ∀ i,cen i=middle m i+(s i*d i)•outward m i)
    (shift : ∀ i,|(d i:ℝ)| ≤ 1/4) (positive : ∀ i,0<s i)
    (cap : ∀ i,s i ≤ ((HullScaleBudget.limit (U m) m A:ℚ):ℝ)) {c : ℝ}
    (pe : ∀ i,|NormalCDF.phi (d i)-HullCalibration.opening c (lam m A) a i| ≤
      beta m A)
    (we : ∀ i : Fin m,|HullTuningScales.weight
      (frame (polygonEdge m i (probe m) (d i)) (Real.sqrt (polygonSquare m i))) (s i)-
        lam m A*(a i:ℝ)| ≤ beta m A)
    (S : Finset (Fin m)) :
    |((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
        (labelEvent (pos m) cen s ((10*(m:ℝ),10*(m:ℝ)^2):Point) S)-
      (∏ i,(1-HullCalibration.opening c (lam m A) a i))*
        HullScore.score (mass m) c (lam m A*HullDecoding.weight a S)| ≤
      (m+2:ℝ)*((m:ℝ)/2^q1 m A)+3*m*beta m A := by
  have conf (i : Fin m) : s i*(|(d i:ℝ)|+((q1 m A:ℝ)+2)) ≤ 1/((m:ℝ)+1) :=
    shift_room (q1_le m A) (positive i).le (cap i) (shift i)
  have h := polygon_score hm a cen s d positive hcen (probe m) (lam_pos m A).le
    (beta_pos m A).le (lam_mul_le hA) pe we (q1 m A) (q1_pos m A) conf S
  simp only [probe_cast] at h
  exact h

theorem fixed_noncanonical {m : ℕ} (hm : 0<m) {A : ℕ} (s : Fin m→ℝ) (cen : Fin m→Point)
    (positive : ∀ i,0<s i) (cap : ∀ i,s i ≤ ((HullScaleBudget.limit (U m) m A:ℚ):ℝ))
    (near : ∀ i,|(cen i).1-(middle m i).1| ≤ s i/2 ∧ |(cen i).2-(middle m i).2| ≤ s i/2) :
    ((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
        (HullNoncanonical.other cen s ((10*(m:ℝ),10*(m:ℝ)^2):Point)) ≤
      (m:ℝ)/2^(2*m+6)+1/(2:ℝ)^(m+5) := by
  have room (i : Fin m) := centre_room (threshold_le m A) (positive i).le (cap i)
    (near i).1 (near i).2
  exact HullNoncanonical.budget (q:=2*m+6) hm (by omega) cen s
    (fun i => (room i).1) (fun i => (room i).2)

end MostLikelyDelaunay.HullBudgetFrame
