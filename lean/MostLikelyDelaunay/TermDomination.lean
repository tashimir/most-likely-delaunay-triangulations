-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.Selection
import MostLikelyDelaunay.SharedCoordinates
import MostLikelyDelaunay.PointwiseMajorants
import MostLikelyDelaunay.LocalMajorants

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.TermDomination

open BlockLaw SharedCoordinates

variable {ι β : Type*}

noncomputable def envelope (g : CellTests.LinearCycle ι) (h : Bridges ι β) (C G t s : ℝ)
    (K : Finset ι) (X : Finset β) (z : Shared ι) : ℝ :=
  (∏ i ∈ K, LocalMajorants.cell C G t (g.field i) (pairs g.predecessor z i)) *
    ∏ x ∈ X, LocalMajorants.bridge C s
      (pairs g.predecessor z (h.left x), pairs g.predecessor z (h.right x))

private theorem cell_range {C G t : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (ht : 0 ≤ t)
    (θ : ℝ) (r : ℝ × ℝ) :
    0 ≤ LocalMajorants.cell C G t θ r ∧ LocalMajorants.cell C G t θ r ≤ 4*C + 2*G*|θ| := by
  unfold LocalMajorants.cell
  have ha := Truncation.clip_nonneg ht r.1
  have hb := Truncation.clip_nonneg ht r.2
  constructor
  · positivity
  · have hsum : Truncation.clip t r.1 + Truncation.clip t r.2 ≤ 1+1 :=
      add_le_add (Truncation.clip_le_one _ _) (Truncation.clip_le_one _ _)
    linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*C)]

private theorem bridge_range {C s : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s)
    (r : LocalMajorants.TwoPairs) :
    0 ≤ LocalMajorants.bridge C s r ∧ LocalMajorants.bridge C s r ≤ 4*C := by
  unfold LocalMajorants.bridge
  have ha := Truncation.clip_nonneg hs r.1.2
  have hb := Truncation.clip_nonneg hs r.2.2
  constructor
  · positivity
  · have hsum : Truncation.clip s r.1.2 + Truncation.clip s r.2.2 ≤ 1+1 :=
      add_le_add (Truncation.clip_le_one _ _) (Truncation.clip_le_one _ _)
    linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*C)]

theorem integrable_envelope (ν : Measure (Shared ι)) [IsFiniteMeasure ν] (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) {C G t s : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (K : Finset ι) (X : Finset β) : Integrable (envelope g h C G t s K X) ν := by
  have hm : Measurable (envelope g h C G t s K X) := by
    unfold envelope
    apply Measurable.mul
    · apply Finset.measurable_fun_prod
      intro i _
      apply (LocalMajorants.measurable_cell _ _ _ _).comp
      unfold pairs
      fun_prop
    · apply Finset.measurable_fun_prod
      intro x _
      apply (LocalMajorants.measurable_bridge _ _).comp
      unfold pairs
      fun_prop
  apply (integrable_const ((∏ i ∈ K, (4*C+2*G*|g.field i|)) * ∏ _x ∈ X, (4*C))).mono'
    hm.aestronglyMeasurable
  filter_upwards with z
  let A := fun i => LocalMajorants.cell C G t (g.field i) (pairs g.predecessor z i)
  let B := fun x => LocalMajorants.bridge C s
    (pairs g.predecessor z (h.left x), pairs g.predecessor z (h.right x))
  have ha i : 0 ≤ A i ∧ A i ≤ 4*C+2*G*|g.field i| := cell_range hC hG ht _ _
  have hb x : 0 ≤ B x ∧ B x ≤ 4*C := bridge_range hC hs _
  change ‖(∏ i ∈ K, A i) * ∏ x ∈ X, B x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => (ha i).1)
    (Finset.prod_nonneg fun x _ => (hb x).1))]
  apply mul_le_mul (Finset.prod_le_prod₀ (fun i _ => (ha i).1) (fun i _ => (ha i).2))
    (Finset.prod_le_prod₀ (fun x _ => (hb x).1) (fun x _ => (hb x).2))
    (Finset.prod_nonneg fun x _ => (hb x).1) (Finset.prod_nonneg fun i _ => (ha i).1.trans (ha i).2)

theorem abs_termMean_le_integral [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) {G C₀ C t s : ℝ}
    (hLip : ∀ x y, |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hs : 0 ≤ s) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C)
    (K H : Finset ι) (X : Finset β)
    (hbc : ∀ i ∈ K, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t)
    (hbridge : ∀ x ∈ X, |h.b x| ≤ C₀*s ∧ |h.c x| ≤ C₀*s) :
    |Selection.termMean μ g h K H X| ≤ ∫ z, envelope g h C G t s K X z ∂sharedLaw μ := by
  let F := LocalMeans.cdf μ
  let d := BridgeTerms.correction F g.predecessor g.a g.b g.c g.field
  let m := BridgeTerms.mainPart F g.a
  let T := BridgeTerms.term μ h.left h.right h.a h.b h.c d m K H X
  have hi : Integrable T (sharedLaw μ) := SplitExpansion.integrable_cdf_term μ F
    (LocalMeans.measurable_cdf μ) (LocalMeans.cdf_mem_unit μ) _ _ _ _ _ _ _ _ _ _ _ _ _
  change |∫ z, T z ∂sharedLaw μ| ≤ _
  apply (abs_integral_le_integral_abs (f := T)).trans
  apply integral_mono hi.abs (integrable_envelope _ g h (zero_le_one.trans hC) hG ht hs K X)
  intro z
  let A := fun i => LocalMajorants.cell C G t (g.field i) (pairs g.predecessor z i)
  let B := fun x => LocalMajorants.bridge C s
    (pairs g.predecessor z (h.left x), pairs g.predecessor z (h.right x))
  let b := fun x => Bridge.response μ (h.a x) (h.b x) (h.c x) (z.2 (h.left x), z.2 (h.right x))
  have hd i (hi : i ∈ K) : |d i z.1 (z.2 i)| ≤ A i :=
    PointwiseMajorants.correction_bound μ hLip hG ht hC hCG g.predecessor g.a g.b g.c g.field
      i z.1 (z.2 i) (hbc i hi).1 (hbc i hi).2
  have hb x (hx : x ∈ X) : |b x| ≤ B x :=
    PointwiseMajorants.bridge_bound μ hsym hLip hG hs hC hCG (h.a x) (h.b x) (h.c x)
      _ _ (hbridge x hx).1 (hbridge x hx).2
  have hm : (∏ i ∈ H, |m i z.1|) ≤ 1 := by
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    change |2*F (g.a i*z.1 i)-1| ≤ 1
    obtain ⟨h0,h1⟩ := LocalMeans.cdf_mem_unit μ (g.a i*z.1 i)
    dsimp [F]
    rw [abs_le]
    constructor <;> linarith
  change |((∏ i ∈ K, d i z.1 (z.2 i)) * ∏ i ∈ H, m i z.1) * ∏ x ∈ X, b x| ≤
    (∏ i ∈ K, A i) * ∏ x ∈ X, B x
  simp only [abs_mul, Finset.abs_prod]
  apply mul_le_mul _ (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hb)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_nonneg fun i hi => (abs_nonneg _).trans (hd i hi))
  exact (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => abs_nonneg _) hm).trans
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hd)

end MostLikelyDelaunay.TermDomination
