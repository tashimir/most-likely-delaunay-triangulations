-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.TaylorBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MostLikelyDelaunay.TaylorIntegral
open TaylorBounds MeasureTheory
open scoped Interval BigOperators

def integralQ (k : ℕ) (r : ℚ) : ℚ :=
  ∑ i ∈ Finset.range (k+1), ((-1/2:ℚ)^i / i.factorial) * (r^(2*i+1)/(2*i+1:ℕ))

private theorem integrand (k : ℕ) (x : ℝ) :
    partialExp k (-(x^2/2))=
    ∑ i ∈ Finset.range (k+1), ((-1/2:ℝ)^i / i.factorial)*x^(2*i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [show -(x^2/2)=(-1/2)*x^2 by ring,mul_pow,pow_mul]
  ring

theorem integralQ_exact (k : ℕ) (r : ℚ) :
    (∫ x in 0..(r:ℝ),partialExp k (-(x^2/2))) = (integralQ k r : ℝ) := by
  simp_rw [integrand]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (by fun_prop : Continuous
    (fun x : ℝ => ((-1/2:ℝ)^i / i.factorial)*x^(2*i))).intervalIntegrable ..)]
  simp [integralQ,intervalIntegral.integral_const_mul,integral_pow]

theorem integralQ_error (K q : ℕ) (hK : 0<K) (hq : 0<q) (cap : q≤2^K)
    (r : ℚ) (hr : |(r:ℝ)|≤K) :
    |(∫ x in 0..(r:ℝ),Real.exp (-(x^2/2))) - (integralQ (degree K) r : ℝ)| ≤ 1/(128*q) := by
  have qpos : 0<(q:ℝ) := by exact_mod_cast hq
  have kpos : 0<(K:ℝ) := by exact_mod_cast hK
  have pcont : Continuous (fun x : ℝ=>partialExp (degree K) (-(x^2/2))) := by
    simp_rw [integrand]
    fun_prop
  rw [←integralQ_exact,←intervalIntegral.integral_sub ((by fun_prop : Continuous (fun x : ℝ=>Real.exp (-(x^2/2)))).intervalIntegrable ..) (pcont.intervalIntegrable ..)]
  have est := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(r:ℝ))
    (C:=1/(128*(q:ℝ)*K)) (f:=fun x=>Real.exp (-(x^2/2))-partialExp (degree K) (-(x^2/2))) (by
      intro x hx
      have size : |x| ≤ (K:ℝ) := by
        have h := Real.dist_le_of_mem_uIcc (Set.uIoc_subset_uIcc hx) (Set.left_mem_uIcc (a:=0) (b:=(r:ℝ)))
        simpa [Real.dist_eq] using h.trans (by simpa [Real.dist_eq] using hr)
      have sq : x^2 ≤ (K:ℝ)^2 := by simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) size 2)
      rw [Real.norm_eq_abs]
      apply (le_div_iff₀ (by positivity)).2
      convert cutoff K q cap (by positivity : 0≤x^2/2) (by linarith : x^2/2 ≤ (K:ℝ)^2/2) using 1; ring)
  rw [Real.norm_eq_abs,sub_zero] at est
  refine est.trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_)
  field_simp

def cdfQ (K : ℕ) (h r : ℚ) : ℚ := 1/2 + h*integralQ (degree K) r

theorem cdfQ_error (K q : ℕ) (hK : 0<K) (hq : 0<q) (cap : q≤2^K)
    (r : ℚ) (hr : |(r:ℝ)|≤K) (h : ℚ) (a : ℝ) (hb : |(h:ℝ)| ≤ 1)
    (accurate : |(h:ℝ)-a| ≤ 1/(128*(q:ℝ)*K)) :
    |(cdfQ K h r:ℝ) - (1/2+a*(∫ x in 0..(r:ℝ),Real.exp (-(x^2/2))))| ≤ 1/(16*q) := by
  let I := ∫ x in 0..(r:ℝ),Real.exp (-(x^2/2))
  let v : ℝ := integralQ (degree K) r
  have area : |I|≤K := by
    have hsize:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=(r:ℝ))
      (C:=1) (f:=fun x=>Real.exp (-(x^2/2))) (fun x _=>by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff];linarith [sq_nonneg x])
    exact (by simpa [I,Real.norm_eq_abs] using hsize : |I|≤|(r:ℝ)|).trans hr
  have a1:=mul_le_mul hb (show |v-I| ≤ 1/(128*q) by rw [abs_sub_comm];exact integralQ_error K q hK hq cap r hr) (abs_nonneg _) (by norm_num)
  have a2:=mul_le_mul accurate area (abs_nonneg _) (by positivity)
  have e : (1/(128*(q:ℝ)*K))*K=1/(128*(q:ℝ)) := by
    have kpos : (K:ℝ)≠0 := by exact_mod_cast hK.ne'
    field_simp
  rw [e] at a2
  have iden : (cdfQ K h r:ℝ)-(1/2+a*I)=(h:ℝ)*(v-I)+((h:ℝ)-a)*I := by
    simp [cdfQ,v];ring
  change |(cdfQ K h r:ℝ)-(1/2+a*I)|≤_
  rw [iden]
  have tri:=abs_add_le ((h:ℝ)*(v-I)) (((h:ℝ)-a)*I)
  rw [abs_mul,abs_mul] at tri
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  calc
    _ ≤ _ := tri
    _ ≤ 1*(1/(128*(q:ℝ)))+1/(128*q) := add_le_add a1 a2
    _ ≤ _ := by field_simp;norm_num

end MostLikelyDelaunay.TaylorIntegral
