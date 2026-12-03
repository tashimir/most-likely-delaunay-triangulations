-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.LogConfinementMoment

open MeasureTheory Set Filter

namespace MostLikelyDelaunay.LogConfinement

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem bounded_integral (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) {f : Ω → ℝ} (hf : Measurable f) {U : ℝ}
    (h : ∀ x∈s, ‖f x‖≤U) : IntegrableOn f s μ ∧ (∫ x in s, ‖f x‖ ∂μ) ≤ U*μ.real s := by
  have le : ∀ᵐ x ∂μ.restrict s, ‖f x‖≤U := (ae_restrict_mem hs).mono h
  have hi : IntegrableOn f s μ := (integrable_const U).mono' hf.aestronglyMeasurable le
  refine ⟨hi,?_⟩
  simpa only [setIntegral_const,smul_eq_mul,mul_comm] using (integral_mono_ae hi.norm (integrable_const U) le)

private theorem log_bound {u : ℝ} {k : ℕ} (hk : 1≤k) (hu : 0≤u) (hm : u≤(2:ℝ)^k) :
    Real.log (1+u) ≤ 2*k := by
  have one : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
  have arg : 1+u ≤ (2:ℝ)^(k+1) := by rw [pow_succ]; linarith
  have h := Real.log_le_log (by positivity) arg
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at h
  have h1 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have kk : (1:ℝ)≤k := by exact_mod_cast hk
  have le := mul_le_mul_of_nonneg_left h1 (show 0≤(k:ℝ)+1 by positivity)
  linarith

private theorem pow_swap (n : ℕ) (b : ℝ) :
    (((2:ℝ)^n)^b) = ((2:ℝ)^b)^n := by
  rw [← Real.rpow_natCast (2:ℝ) n,← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2:ℝ)^b) n,← Real.rpow_mul (by norm_num),mul_comm]

theorem tail_to_moment (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hm : Measurable X) (hX : ∀ x, 0≤X x) (h : TailLaw (tail μ X)) :
    HasMoment μ X := by
  obtain ⟨C,_,γ,hγ,H⟩ := h
  let g : ℝ := γ
  have hg : 0<g := by dsimp [g]; exact_mod_cast hγ
  let a := g/2
  have ha : 0<a := by dsimp [a]; positivity
  let f := fun x => (Real.log (1+X x))^a
  let R := fun i : ℕ => (2:ℝ)^(2^i:ℕ)
  let band := fun i : ℕ => {x : Ω | X x ≤ R i ∧ ∀ j : ℕ, j < i → R j<X x}
  have meas (i : ℕ) : MeasurableSet (band i) :=
    (measurableSet_le hm measurable_const).inter (by
      change MeasurableSet {x : Ω | ∀ j : ℕ, ∀ _ : j < i, R j < X x}
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt measurable_const hm)
  have cover : (⋃ i,band i)=univ := by
    apply eq_univ_of_forall; intro x
    have ex : ∃ i, X x≤R i := by
      obtain ⟨i,hi⟩ := exists_nat_ge (X x)
      refine ⟨i, hi.trans ?_⟩
      dsimp [R]
      exact_mod_cast ((show i<2^i from Nat.lt_two_pow_self).le.trans (show 2^i<2^(2^i) from Nat.lt_two_pow_self).le)
    classical
    exact mem_iUnion.mpr ⟨Nat.find ex,Nat.find_spec ex,fun j hj => lt_of_not_ge (Nat.find_min ex hj)⟩
  let U := fun i : ℕ => ((2:ℝ)*2^i)^a
  have bound (i : ℕ) : IntegrableOn f (band i) μ ∧ (∫ x in band i, ‖f x‖ ∂μ) ≤ U i * μ.real (band i) := by
    apply bounded_integral μ (meas i) (by dsimp [f]; fun_prop)
    intro x hx
    have hlog : 0≤Real.log (1+X x) := Real.log_nonneg (by linarith [hX x])
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hlog _)]
    apply Real.rpow_le_rpow hlog _ ha.le
    simpa using (log_bound (k:=2^i) (one_le_pow₀ (by decide)) (hX x) hx.1)
  have rare (n : ℕ) : μ.real (band (n+1))≤C/((2:ℝ)^n)^g := by
    have sub : band (n+1) ⊆ {x | R n < X x} := fun _ hx => hx.2 n (Nat.lt_succ_self n)
    exact (measureReal_mono (μ:=μ) sub).trans (by simpa [tail,R,g] using H (2^n) (show 0<2^n by positivity))
  let r := (2:ℝ)^(a-g)
  have rp : 0≤r := by dsimp [r]; positivity
  have r1 : r<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by dsimp [a]; linarith)
  have normsum : Summable fun n => ∫ x in band n, ‖f x‖ ∂μ := by
    apply (summable_nat_add_iff 1).1
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) _
      ((summable_geometric_of_lt_one rp r1).mul_left ((4:ℝ)^a*C))
    intro n
    apply (bound (n+1)).2.trans
    apply (mul_le_mul_of_nonneg_left (rare n) (show 0≤U (n+1) by dsimp [U]; positivity)).trans
    apply le_of_eq
    change ((2:ℝ)*2^(n+1))^a*(C/((2:ℝ)^n)^g) = 4^a*C*((2:ℝ)^(a-g))^n
    rw [pow_succ,show (2:ℝ)*(2^n*2)=4*2^n by ring,Real.mul_rpow (by norm_num) (by positivity),
      pow_swap n a,pow_swap n g,Real.rpow_sub (by norm_num : (0:ℝ)<2),div_pow]
    ring
  refine ⟨a,ha,?_⟩
  have total := integrableOn_iUnion_of_summable_integral_norm (fun n => (bound n).1) normsum
  rwa [cover,integrableOn_univ] at total

end MostLikelyDelaunay.LogConfinement
