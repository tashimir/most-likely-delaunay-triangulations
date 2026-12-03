-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.BlockFactors
import MostLikelyDelaunay.ConstantDecoding
import MostLikelyDelaunay.NonconstantBlock

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.BlockMarginals

open CellTests FieldLaw FieldResponse Truncation NonconstantBlock

abbrev envelope (D G C : ℝ) := 2*C+18*D+3*G
abbrev phaseError (D G : ℝ) := 72*D*G
abbrev productError (E F L B : ℝ) := 2*E*(2*B+F*L)+F*L

variable {V I : Type*} {C : V → Type*} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (C v)] [∀ v, DecidableEq (C v)]

theorem from_cycles (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : (v : V) → LinearCycle (C v)) (d : (v : V) → C v) (lam : ℝ)
    (h : BlockLaw.Bridges (Sigma C) I) {C₀ D G t t' Cν L B M : ℝ}
    (P : FixedBridges.Parameters μ (CycleMarginals.flatten (fieldCycles g d (-lam))) h C₀ D G t t')
    (m : ℕ) (hm : Fintype.card (Sigma C) ≤ m) (hm1 : 1 ≤ m)
    (hinj : ∀ v, Function.Injective (g v).predecessor)
    (hfix : ∀ v q, (g v).predecessor q ≠ q)
    (hκ : ∀ v q, |CycleCoefficient.kappa μ ((g v).a ((g v).predecessor q)) ((g v).a q)
      ((g v).b q) ((g v).c q)| ≤ 2*Cν*mean μ t)
    (hM : ∀ v, bias μ (g v) (d v) lam = M)
    (hC : 0 ≤ Cν) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hbias : |M| ≤ B*joint μ t t') (hfield : |lam| ≤ L*joint μ t t')
    (hfieldA : |lam| ≤ mean μ t)
    (hsmall : 12*D*m*mean μ t ≤ 1/4)
    (henv : envelope D G Cν*m*mean μ t ≤ 1/16) :
    (∀ (s : Sigma C ⊕ I → Bool) (U : Finset V),
      |(∏ v ∈ U, normalized μ (fieldCycles g d (-lam) v) (fun q => s (.inl ⟨v,q⟩)))-1| ≤ 1/8) ∧
    ∀ S : Finset V, |(∏ v, normalized μ (fieldCycles g d (-lam) v) (fun _ => ConstantDecoding.phase S v))-
      ((∏ v, normalized μ (fieldCycles g d (-lam) v) (fun _ => false))-2*M*S.card)| ≤
      productError (envelope D G Cν) (phaseError D G) L B*m^2*mean μ t*joint μ t t' := by
  classical
  let n (v : V) : ℝ := Fintype.card (C v)
  let A := mean μ t
  let E := envelope D G Cν
  let F := phaseError D G
  have hD : 0 ≤ D := zero_le_one.trans P.one_le_C
  have hG := P.nonneg_G
  have hA : 0 ≤ A := mean_nonneg μ P.nonneg_t
  have hn1 v : 1 ≤ n v := by
    have : Nonempty (C v) := ⟨d v⟩
    dsimp [n]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_pos_iff.mpr this).ne'
  have hn v : 0 ≤ n v := zero_le_one.trans (hn1 v)
  have hnSum : (∑ v, n v) ≤ m := by
    change (∑ v, (Fintype.card (C v):ℝ)) ≤ m
    exact_mod_cast (Fintype.card_sigma.symm.le.trans hm : (∑ v, Fintype.card (C v)) ≤ m)
  have hcard : (Fintype.card V:ℝ) ≤ m := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun i _ => hn1 i)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at this
    exact this.trans hnSum
  have nv v : n v ≤ m := (Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ v)).trans hnSum
  have hE : 0 ≤ E := by dsimp [E,envelope]; positivity
  have X v : 12*D*n v*A ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nv v) (by positivity)) hA).trans hsmall
  have expX v : Real.exp (12*D*n v*A) ≤ 3/2 := by
    have hx : 0 ≤ 12*D*n v*A := by have := hn v; positivity
    have := BlockFactors.exp_error hx (le_trans (X v) (by norm_num))
    linarith [X v]
  have cell (v : V) (s : C v → Bool) :
      |normalized μ (fieldCycles g d (-lam) v) s-1| ≤ E*n v*A := by
    apply (CycleEnvelope.factor_bound μ P.symmetry (g v) (d v) (-lam) s (hinj v) (hfix v)
      P.lipschitz P.nonneg_G P.nonneg_t P.one_le_C P.coeff_scale P.le_C (fun q => P.coeff_cell ⟨v,q⟩)
      (hκ v) (expX v)).trans
    rw [abs_neg]
    exact BlockFactors.cell_envelope (hn1 v) hA hD hG (X v) hfieldA
  constructor
  · intro s U
    have bs := BlockFactors.subset_bounds U _ n hn hnSum hA hE
      (fun v => cell v (fun q => s (.inl ⟨v,q⟩))) henv
    exact abs_le.mpr ⟨by linarith only [bs.1], by linarith only [bs.2]⟩
  · intro S
    let prob (v : V) (z : Bool) := normalized μ (fieldCycles g d (-lam) v) (fun _ => z)
    have gap v : |prob v true - prob v false + 2*M| ≤ F*n v*A*|lam| := by
      rw [← hM v]
      exact PhaseAffine.phase_deviation μ P.symmetry (g v) (d v) lam (hinj v) P.lipschitz
        hG P.nonneg_t P.one_le_C P.coeff_scale P.le_C (fun i => P.coeff_cell ⟨v,i⟩) (expX v)
    exact BlockFactors.affine_budget prob n S hn hnSum hcard (by exact_mod_cast hm1) hA (mean_le_one μ P.nonneg_t)
      (joint_nonneg μ P.nonneg_t P.nonneg_s) hE (by dsimp [F,phaseError]; positivity)
      hL hB hbias hfield (henv.trans (by norm_num)) (fun v z => cell v (fun _ => z)) gap

end MostLikelyDelaunay.BlockMarginals
