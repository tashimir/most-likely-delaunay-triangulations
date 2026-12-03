-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullAntiConcentration
import MostLikelyDelaunay.SharedCoordinates

set_option maxHeartbeats 800000

namespace MostLikelyDelaunay.HullJitterBall
open IncirclePolynomial HullAntiConcentration MeasureTheory ProbabilityTheory Set
open scoped ENNReal

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

def sqDist (a b : Point) : ℝ := (b.1-a.1)^2+(b.2-a.2)^2

private theorem axis (d : ℝ) {b : ℝ} (hb : 0≤b) :
    (gaussianReal 0 1).real {x:ℝ | |x-d|≤b} ≤ b := by
  have e : {x:ℝ | |x-d|≤b} = (fun x:ℝ=>x-d) ⁻¹' Icc (-b) b := by
    ext x;exact (abs_le (a:=x-d) (b:=b))
  rw [e,←map_measureReal_apply_of_aemeasurable (show AEMeasurable (fun x:ℝ=>x-d) (gaussianReal 0 1) by fun_prop) measurableSet_Icc,
    gaussianReal_map_sub_const]
  simpa using interval_probability (0-d) (v:=1) (r:=1) (δ:=b) (by norm_num) (by norm_num) hb

theorem small_ball (a c : Point) {s s₀ b : ℝ} (h₀ : 0<s₀) (hs : s₀≤s) (hb : 0≤b) :
    standardPair.real {z : Point | sqDist a (c+s • z) ≤ (s₀*b)^2} ≤ b^2 := by
  let dx := (a.1-c.1)/s
  let dy := (a.2-c.2)/s
  have sp := h₀.trans_le hs
  have sub : {z : Point | sqDist a (c+s • z) ≤ (s₀*b)^2} ⊆
      {x : ℝ | |x-dx|≤b} ×ˢ {y : ℝ | |y-dy|≤b} := by
    intro z hz
    change (c.1+s*z.1-a.1)^2+(c.2+s*z.2-a.2)^2≤(s₀*b)^2 at hz
    have x : |c.1+s*z.1-a.1|≤s*b := by
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg sp.le hb)).mp
      rw [sq_abs];exact (by nlinarith only [hz,sq_nonneg (c.2+s*z.2-a.2)] : _≤(s₀*b)^2) |>.trans
        (pow_le_pow_left₀ (mul_nonneg h₀.le hb) (mul_le_mul_of_nonneg_right hs hb) 2)
    have y : |c.2+s*z.2-a.2|≤s*b := by
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg sp.le hb)).mp
      rw [sq_abs];exact (by nlinarith only [hz,sq_nonneg (c.1+s*z.1-a.1)] : _≤(s₀*b)^2) |>.trans
        (pow_le_pow_left₀ (mul_nonneg h₀.le hb) (mul_le_mul_of_nonneg_right hs hb) 2)
    have scale (a c z : ℝ) : c+s*z-a=s*(z-(a-c)/s) := by field_simp;ring
    rw [scale,abs_mul,abs_of_pos sp] at x y
    exact ⟨(mul_le_mul_iff_right₀ sp).mp x,(mul_le_mul_iff_right₀ sp).mp y⟩
  have h := measureReal_mono (μ:=standardPair) sub
  unfold standardPair at h
  rw [measureReal_prod_prod] at h
  exact h.trans ((mul_le_mul (axis dx hb) (axis dy hb) measureReal_nonneg hb).trans_eq (sq b).symm)

theorem orient_given (a b c : Point) {s s₀ t : ℝ} (h₀ : 0<s₀) (hs : s₀≤s) (ht : 0<t)
    (sep : (s₀*t)^2≤sqDist a b) :
    standardPair.real {z : Point | |orient a b (c+s • z)| ≤ s₀^2*t^2} ≤ t := by
  let δ:=s₀^2*t^2
  have law:=orientation_law a b c s
  have var : (s₀^2*t)^2 ≤ (-(b.2-a.2)*s)^2 + ((b.1-a.1)*s)^2 := by
    have v := mul_le_mul (pow_le_pow_left₀ h₀.le hs 2) sep (sq_nonneg _) (sq_nonneg _)
    dsimp [sqDist] at v
    nlinarith only [v]
  have interval := interval_probability (orient a b c)
    (v:=squareNN (-(b.2-a.2)*s)+squareNN ((b.1-a.1)*s)) (r:=s₀^2*t) (δ:=δ)
    (by positivity) var (by dsimp [δ];positivity)
  have safe : {z : Point | |orient a b (c+s • z)|≤δ} =
      (fun z : Point=>orient a b (c+s • z)) ⁻¹' Icc (-δ) δ := by ext z;exact (abs_le (a:=orient a b (c+s • z)) (b:=δ))
  rw [safe,←map_measureReal_apply_of_aemeasurable law.aemeasurable measurableSet_Icc,law.map_eq]
  exact interval.trans_eq (by dsimp [δ];field_simp)

end MostLikelyDelaunay.HullJitterBall
