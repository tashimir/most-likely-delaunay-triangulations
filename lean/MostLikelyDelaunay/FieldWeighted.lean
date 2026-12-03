-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.CycleRemainder

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.FieldWeighted

open BlockLaw SharedCoordinates LocalMajorants Truncation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem mixed_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (pred : ι → ι) (hp : Function.Injective pred) (K H : Finset ι)
    (M : ι → Pair → ℝ) (b : ι → ℝ → ℝ)
    (hM : ∀ i, Measurable (M i)) (hm : ∀ i, Integrable (M i) (μ.prod μ)) (hM₀ : ∀ i r, 0 ≤ M i r)
    (hb : ∀ i, Measurable (b i)) (hb₀ : ∀ i u, 0 ≤ b i u ∧ b i u ≤ 2)
    (hmean : ∀ i, (∫ u, b i u ∂μ) = 1) {v : ℝ}
    (hbound : ∀ i ∈ K, (∫ r, M i r ∂μ.prod μ) ≤ v) :
    (∫ z, (∏ i ∈ K, M i (pairs pred z i)) * ∏ i ∈ H, b i (z.1 i) ∂sharedLaw μ) ≤ (2*v)^K.card := by
  classical
  let e := Equiv.ofBijective pred ((Finite.injective_iff_bijective).mp hp)
  let l (i : ι) (r : Pair) := if i ∈ K then M i r else 1
  let f (i : ι) (r : Pair) := if pred i ∈ H then b (pred i) r.1 else 1
  let P (w : ι → Pair) := ∏ i, l i (w i) * f i (w i)
  have hmP : Measurable P := by
    apply Finset.univ.measurable_fun_prod
    intro i _
    apply Measurable.mul
    · by_cases hi : i ∈ K
      · simpa only [l, hi, ↓reduceIte, Function.comp_def] using (hM i).comp (measurable_pi_apply (X := fun _ : ι => Pair) i)
      · simp [l, hi]
    · by_cases hi : pred i ∈ H
      · simpa only [f, hi, ↓reduceIte, Function.comp_def] using (hb (pred i)).comp (measurable_fst.comp (measurable_pi_apply (X := fun _ : ι => Pair) i))
      · simp [f, hi]
  have point (z : Shared ι) : (∏ i ∈ K, M i (pairs pred z i)) * ∏ i ∈ H, b i (z.1 i) = P (pairs pred z) := by
    unfold P
    rw [Finset.prod_mul_distrib]
    congr 1
    · simp [l]
    · let f₀ (i : ι) := if i ∈ H then b i (z.1 i) else 1
      change _ = ∏ i, f₀ (e i)
      rw [Equiv.prod_comp]
      simp [f₀]
  have push := pairs_preserve μ pred hp
  have hfac (i : ι) : (∫ r, l i r * f i r ∂μ.prod μ) ≤ (if i ∈ K then 2*v else 1) := by
    by_cases hi : i ∈ K
    · simp only [hi, ite_true, l]
      calc
        _ ≤ ∫ r, 2*M i r ∂μ.prod μ := by
          apply integral_mono_of_nonneg (hgi := (hm i).const_mul 2)
          · filter_upwards with r
            exact mul_nonneg (hM₀ i r) (by by_cases h : pred i ∈ H <;> simp [f,h,(hb₀ _ _).1])
          · filter_upwards with r
            rw [mul_comm (M i r)]
            exact mul_le_mul_of_nonneg_right
              (show f i r ≤ 2 by by_cases h : pred i ∈ H <;> simp [f,h,(hb₀ _ _).2]) (hM₀ _ _)
        _ ≤ _ := by rw [integral_const_mul]; linarith only [hbound i hi]
    · simp only [hi, ite_false, l, one_mul]
      by_cases hi' : pred i ∈ H
      · simp [f,hi', integral_fun_fst, hmean]
      · simp [f,hi']
  calc
    _ = ∫ z, P (pairs pred z) ∂sharedLaw μ := by simp_rw [point]
    _ = ∫ w, P w ∂Measure.pi (fun _ : ι => μ.prod μ) := by
      rw [← push.map_eq, integral_map push.measurable.aemeasurable hmP.aestronglyMeasurable]
    _ = ∏ i, ∫ r, l i r * f i r ∂μ.prod μ := integral_fintype_prod_eq_prod (μ := fun _ : ι => μ.prod μ) (fun i r => l i r * f i r)
    _ ≤ ∏ i, (if i ∈ K then 2*v else 1) := by
      apply Finset.prod_le_prod₀ _ (fun i _ => hfac i)
      intro i _
      apply integral_nonneg
      intro r
      apply mul_nonneg
      · by_cases hi : i ∈ K <;> simp [l,hi, hM₀]
      · by_cases hi : pred i ∈ H <;> simp [f,hi, (hb₀ _ _).1]
    _ = _ := by simp

omit [Fintype ι] in
private theorem polynomial {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (S : Finset ι) (η : Ω → ℝ) (f b M : ι → Ω → ℝ) (B : ℝ) (v : ℝ)
    (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hη : Measurable η) (hηB : ∀ z, |η z| ≤ B)
    (hfm : ∀ i, Measurable (f i)) (hbm : ∀ i, Measurable (b i)) (hMm : ∀ i, Measurable (M i))
    (hf : ∀ i z, |f i z| ≤ 2) (hb : ∀ i z, 0 ≤ b i z ∧ b i z ≤ 2)
    (hM : ∀ i ∈ S, ∃ D, ∀ z, |M i z| ≤ D)
    (hinc : ∀ i ∈ S, ∀ z, |f i z - b i z| ≤ M i z)
    (hmix : ∀ K ∈ S.powerset, (∫ z, (∏ i ∈ K, M i z) * ∏ i ∈ S \ K, b i z ∂ν) ≤ v^K.card) :
    |(∫ z, η z * ∏ i ∈ S, f i z ∂ν) - (∫ z, η z * ∏ i ∈ S, b i z ∂ν)| ≤
       B * (Real.exp (S.card*v) - 1) := by
  classical
  let P := S.powerset.erase ∅
  let R (K : Finset ι) (z : Ω) := (∏ i ∈ K, M i z) * ∏ i ∈ S \ K, b i z
  have intprod (f' : ι → Ω → ℝ) (hf' : ∀ i, Measurable (f' i)) (h2 : ∀ i z, |f' i z| ≤ 2) :
      Integrable (fun z => η z * ∏ i ∈ S, f' i z) ν := by
    apply (integrable_const (μ := ν) (B*2^S.card)).mono' (hη.mul (S.measurable_fun_prod fun i _ => hf' i)).aestronglyMeasurable
    filter_upwards with z
    change ‖η z * ∏ i ∈ S, f' i z‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    exact mul_le_mul (hηB z) (by simpa using Finset.prod_le_prod₀ (s := S) (fun i _ => abs_nonneg (f' i z)) (fun i _ => h2 i z)) (Finset.prod_nonneg fun _ _ => abs_nonneg _) hB
  have point (z : Ω) : |(∏ i ∈ S, f i z) - ∏ i ∈ S, b i z| ≤ ∑ K ∈ P, R K z := by
    let T (K : Finset ι) := (∏ i ∈ K, (f i z - b i z)) * ∏ i ∈ S\K, b i z
    have he := Finset.prod_add (fun i => f i z - b i z) (fun i => b i z) S
    simp only [sub_add_cancel] at he
    change _ = ∑ K ∈ S.powerset, T K at he
    rw [he, ← Finset.sum_erase_add S.powerset T (a := ∅) (by simp)]
    change |(∑ K ∈ P, T K) + T ∅ - _| ≤ _
    simp only [T, Finset.prod_empty, Finset.sdiff_empty, one_mul, add_sub_cancel_right]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro K hK
    have sub := Finset.mem_powerset.mp (Finset.mem_erase.mp hK).2
    have pos := Finset.prod_nonneg (s := S\K) (fun i _ => (hb i z).1)
    rw [abs_mul, abs_of_nonneg pos, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => hinc i (sub hi) z)) pos
  choose D hD using hM
  have hInt (K : Finset ι) (hK : K ∈ P) : Integrable (R K) ν := by
    have sub := Finset.mem_powerset.mp (Finset.mem_erase.mp hK).2
    let cap i := if hi : i ∈ S then D i hi else 0
    apply (integrable_const (μ := ν) ((∏ i ∈ K, cap i) * 2^(S\K).card)).mono'
      ((K.measurable_fun_prod fun i _ => hMm i).mul ((S\K).measurable_fun_prod fun i _ => hbm i)).aestronglyMeasurable
    filter_upwards with z
    change ‖(∏ i ∈ K, M i z) * ∏ i ∈ S\K, b i z‖ ≤ _
    simp only [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have hh i (hi : i ∈ K) : |M i z| ≤ cap i := by simpa [cap, sub hi] using hD i (sub hi) z
    have hbabs (i : ι) : |b i z| ≤ 2 := by rw [abs_of_nonneg (hb i z).1]; exact (hb i z).2
    have hprod : (∏ i ∈ S\K, |b i z|) ≤ 2^(S\K).card := by
      simpa using Finset.prod_le_prod₀ (s := S\K) (fun i _ => abs_nonneg (b i z)) (fun i _ => hbabs i)
    exact mul_le_mul (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) hh) hprod
      (Finset.prod_nonneg fun i _ => abs_nonneg _) (Finset.prod_nonneg fun i hi => (abs_nonneg _).trans (hh i hi))
  rw [← integral_sub (intprod f hfm hf) (intprod b hbm fun i z => by rw [abs_of_nonneg (hb i z).1]; exact (hb i z).2)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ z, B * ∑ K ∈ P, R K z ∂ν := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) ((integrable_finsetSum _ hInt).const_mul B)
      filter_upwards with z
      change |η z * _ - η z * _| ≤ _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hηB z) (point z) (abs_nonneg _) hB
    _ = B * ∑ K ∈ P, ∫ z, R K z ∂ν := by rw [integral_const_mul, integral_finsetSum P hInt]
    _ ≤ B * ∑ K ∈ P, v^K.card := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun K hK => hmix K (Finset.mem_erase.mp hK).2)) hB
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hB
      have he := Finset.sum_erase_add S.powerset (fun K : Finset ι => v^K.card) (a := ∅) (by simp)
      have hpow : (∑ K ∈ S.powerset, v^K.card) = (1+v)^S.card := by
        simpa using (Finset.prod_one_add (f := fun _ : ι => v) S).symm
      rw [hpow] at he
      have hm : (1+v)^S.card ≤ Real.exp (S.card*v) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) (by linarith only [Real.add_one_le_exp v]) _
      dsimp only [P]
      simp only [Finset.card_empty, pow_zero] at he
      linarith

theorem product_difference (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (g : CellTests.LinearCycle ι)
    (hp : Function.Injective g.predecessor) {G C₀ C t : ℝ}
    (hLip : ∀ x y, |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (S : Finset ι) (hbc : ∀ i ∈ S, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t)
    (hθ : ∀ i ∈ S, |g.field i| ≤ mean μ t) (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (η : Shared ι → ℝ) (B : ℝ) (hB : 0 ≤ B) (hηmeas : Measurable η) (hηbdd : ∀ z, |η z| ≤ B) :
    |(∫ z, η z * ∏ i ∈ S, (1 + a i * (2*LocalMeans.cdf μ (level g z i)-1)) ∂sharedLaw μ) -
      (∫ z, η z * ∏ i ∈ S, (1 + a i * BridgeTerms.mainPart (LocalMeans.cdf μ) g.a i z.1) ∂sharedLaw μ)| ≤
      B*(Real.exp (12*C*S.card*mean μ t)-1) := by
  classical
  let cdf := LocalMeans.cdf μ
  let f i (z : Shared ι) := 1 + a i * (2*cdf (level g z i) - 1)
  let xi i (u : ℝ) := 2*cdf (g.a i*u)-1
  let b i u := 1 + a i * xi i u
  let M i := cell C G t (g.field i)
  let v := 6*C*mean μ t
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hv : 0 ≤ v := by dsimp [v]; exact mul_nonneg (by positivity) (mean_nonneg μ ht)
  have hF : Measurable cdf := LocalMeans.measurable_cdf μ
  have hX (r : ℝ) : |2*cdf r-1| ≤ 1 := by
    obtain ⟨h0,h1⟩ := LocalMeans.cdf_mem_unit μ r
    change |2*LocalMeans.cdf μ r-1| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  have hscale (i : ι) (r : ℝ) : 0 ≤ 1 + a i*(2*cdf r-1) ∧ 1 + a i*(2*cdf r-1) ≤ 2 := by
    have hu : |a i*(2*cdf r-1)| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul (ha i) (hX r) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    obtain ⟨hl,hr⟩ := abs_le.mp hu
    constructor <;> linarith
  have hb (i : ι) (u : ℝ) : 0 ≤ b i u ∧ b i u ≤ 2 := hscale i _
  have hbm (i : ι) : Measurable (b i) := by dsimp [b,xi]; fun_prop
  have hxm (i : ι) : Measurable (xi i) := by dsimp [xi]; fun_prop
  have hmean (i : ι) : (∫ u, b i u ∂μ) = 1 := by
    have hi : Integrable (xi i) μ := (integrable_const (1:ℝ)).mono' (hxm i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by simpa [Real.norm_eq_abs,xi] using hX (g.a i*u))
    have hh := Bridge.response_odd hsym (g.a i) 0 0 0 0
    simp only [neg_zero] at hh
    rw [PointwiseMajorants.response_eq_integral_cdf] at hh
    simp only [mul_zero, add_zero, sub_zero] at hh
    have hz : (∫ u, xi i u ∂μ) = 0 := by change (∫ u, 2*LocalMeans.cdf μ (g.a i*u)-1 ∂μ)=0; linarith
    dsimp only [b]
    rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,hz]
    simp
  have hm (i : ι) : Measurable (M i) := measurable_cell _ _ _ _
  have hMrange (i : ι) (r : Pair) : 0 ≤ M i r ∧ M i r ≤ 4*C+2*G*|g.field i| := by
    dsimp [M,cell]
    have h1 := clip_nonneg ht r.1
    have h2 := clip_nonneg ht r.2
    constructor
    · positivity
    · have hh := add_le_add (clip_le_one t r.1) (clip_le_one t r.2)
      linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*C by positivity)]
  have hMi (i : ι) : Integrable (M i) (μ.prod μ) :=
    (integrable_const (4*C+2*G*|g.field i|)).mono' (hm i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs,abs_of_nonneg (hMrange i r).1]; exact (hMrange i r).2)
  have fact := polynomial (sharedLaw μ) S η f (fun i z => b i (z.1 i))
    (fun i z => M i (pairs g.predecessor z i)) B (2*v) hB (by positivity) hηmeas hηbdd
  have eq : 12*C*S.card*mean μ t = S.card*(2*v) := by dsimp [v]; ring
  rw [eq]
  apply fact
  · intro i; dsimp [f,level]; fun_prop
  · intro i; exact (hbm i).comp ((measurable_pi_apply i).comp measurable_fst)
  · intro i; apply (hm i).comp; unfold pairs; fun_prop
  · intro i z; exact (abs_of_nonneg (hscale i _).1).symm ▸ (hscale i _).2
  · exact fun i z => hb i _
  · intro i _
    exact ⟨_, fun z => by rw [abs_of_nonneg (hMrange i _).1]; exact (hMrange i _).2⟩
  · intro i hi z
    have hd := PointwiseMajorants.correction_bound μ hLip hG ht hC hCG g.predecessor g.a g.b g.c g.field i z.1 (z.2 i)
      (hbc i hi).1 (hbc i hi).2
    have hpoint : f i z - b i (z.1 i) = a i * BridgeTerms.correction cdf g.predecessor g.a g.b g.c g.field i z.1 (z.2 i) := by
      dsimp [f,b,xi,level,BridgeTerms.correction,BridgeTerms.mainPart]; ring
    rw [hpoint,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans hd
  · intro K hK
    exact mixed_integral μ g.predecessor hp K (S\K) M b hm hMi (fun i r => (hMrange i r).1) hbm hb hmean
      (fun i hi => cell_bound μ ht hG hGC (hθ i (Finset.mem_powerset.mp hK hi)))

end MostLikelyDelaunay.FieldWeighted
