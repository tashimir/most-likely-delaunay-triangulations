-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.StabilityCompletion

namespace MostLikelyDelaunay.StabilityPrecision
open IncirclePolynomial LocalCircumdisk StabilityFaces StabilityCompletion CompletionTheorem

def dyadic (B BR BT : ℕ) : ℚ := 1/2^(exponent B BR BT)

private theorem castScale (B BR BT : ℕ) : ((dyadic B BR BT:ℚ):ℝ)=1/(2:ℝ)^exponent B BR BT := by
  simp [dyadic]

theorem all_budgets {B BR BT : ℕ} {R τ t : ℝ} (hr : 0≤R) (cap : R+2≤(2:ℝ)^BR)
    (tol : 1/(2:ℝ)^BT≤τ) (minT : 1/(2:ℝ)^BT≤t) :
    let σ : ℝ := dyadic B BR BT
    0<σ ∧ σ*(R+2)≤1 ∧ ((2:ℝ)^(certBits B))^2*(σ*(R+2))<1 ∧
    320*σ*(R+2)^2≤τ ∧ 2*(σ*(R+2))≤1/800 ∧ 2*(σ*(R+2))≤t/800 := by
  dsimp only
  rw [castScale]
  obtain ⟨pos,small,strict,taylor⟩:=scale (B:=B) hr cap tol
  refine ⟨pos,small,strict,taylor,?_⟩
  let a : ℝ:=2^certBits B
  let v : ℝ:=2^BR
  let u : ℝ:=2^BT
  have a1 : 1≤a^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have u1 : 1≤u := one_le_pow₀ (by norm_num)
  have dv : 2≤v := by linarith only [cap,hr]
  have cu : (0:ℝ)<u := by linarith
  have av : 0<a^2*v^2 := by positivity
  have low : (R+2)*2≤v^2 := (mul_le_mul_of_nonneg_right cap (by norm_num)).trans (by nlinarith only [dv,sq_nonneg (v-2)])
  have base : v^2≤a^2*v^2 := le_mul_of_one_le_left (sq_nonneg v) a1
  have den : (2:ℝ)^exponent B BR BT=a^2*v^2*u*1024 := by
    simp only [exponent,pow_add,a,v,u,pow_two];norm_num;ring
  have tiny : 2*(1/(2:ℝ)^exponent B BR BT*(R+2))≤(1/u)/800 := by
    rw [den]
    field_simp
    rw [div_le_iff₀ (show 0<a^2 by positivity)]
    nlinarith only [low,base,sq_nonneg v]
  constructor
  · apply tiny.trans;apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [one_div] using (div_le_one₀ cu).2 u1
  · exact tiny.trans (div_le_div_of_nonneg_right minT (by norm_num))

private theorem radius_le {z : Point} {d : ℝ} (h : IncircleStability.Box d z) : radius z≤2*d := by
  have nn := (abs_nonneg _).trans h.1
  have x := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have y := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [sq_abs] at x y
  unfold radius normSq
  apply Real.sqrt_le_iff.mpr
  exact ⟨by linarith,by nlinarith only [x,y,sq_nonneg d]⟩

theorem confined {ps cs : List GridCurves.Point} {L : Type*} (idx : L→Labels ps cs)
    (q : Sites L) {BR BT : ℕ} {R τ t : ℝ} (hr : 0≤R) (cap : R+2≤(2:ℝ)^BR)
    (tol : 1/(2:ℝ)^BT≤τ) (minT : 1/(2:ℝ)^BT≤t)
    (moves : ∀ i,IncircleStability.Box ((dyadic (bitTime ps cs) BR BT:ℝ)*(R+2)) (q i-base ps cs (idx i))) :
    Preserves (fun i => base ps cs (idx i)) q ∧
    ∀ i,radius (q i-base ps cs (idx i))≤1/800 ∧ radius (q i-base ps cs (idx i))≤t/800 := by
  obtain ⟨pos,small,strict,_,one,pt⟩:=all_budgets (B:=bitTime ps cs) hr cap tol minT
  constructor
  · apply preserves_strict (p:=fun i => (output ps cs).get (idx i)) (B:=bitTime ps cs)
        (fun i => coordinate_bound _ _ (List.get_mem ..)) (fun i => moves i) _ small strict
    exact mul_nonneg pos.le (by linarith)
  · exact fun i => ⟨(radius_le (moves i)).trans one,(radius_le (moves i)).trans pt⟩

end MostLikelyDelaunay.StabilityPrecision
