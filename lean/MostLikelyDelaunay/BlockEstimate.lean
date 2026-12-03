-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.Reindex
import MostLikelyDelaunay.CycleFormula
import MostLikelyDelaunay.Marginal

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.BlockEstimate

open Pattern FixedBridges Selection LeadingBridge BlockLaw

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]

noncomputable def row (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) (s : ι ⊕ β → Bool) (X : Finset β) (K : Finset ι) : ℝ :=
  ∑ H ∈ (Finset.univ \ K).powerset, Reindex.weight s K H X * termMean μ g h K H X

noncomputable def sector (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) (s : ι ⊕ β → Bool) (X : Finset β) : ℝ :=
  ∑ K, row μ g h s X K

noncomputable def pair (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) (s : ι ⊕ β → Bool) (q : ι) (x : β) : ℝ :=
  signOf (s (.inl q)) * signOf (s (.inr x)) *
    ∫ v, raw g h {q} {x} v ∂(sharedLaw μ).prod (privateLaw μ)

omit [Fintype β] [DecidableEq β] in
private theorem row_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) (s : ι ⊕ β → Bool) (X : Finset β) (K : Finset ι) :
    |row μ g h s X K| ≤ ∑ H ∈ (Finset.univ \ K).powerset, |termMean μ g h K H X| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro H _
  rw [abs_mul, Reindex.abs_weight, one_mul]

private theorem row_pair (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (s : ι ⊕ β → Bool)
    {C₀ C G t a : ℝ} (P : Parameters μ g h C₀ C G t a) (q : ι) (x : β)
    (hz : g.field q = 0) : row μ g h s {x} {q} = pair μ g h s q x := by
  unfold row pair
  rw [Finset.sum_eq_single ∅, pair_correlation μ P.symmetry g h P.incidence]
  · simp [Reindex.weight]
  · intro H hH hne
    have hd : Disjoint ({q}: Finset ι) H := Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hH hj)).2 hi
    rw [single_correction_main_zero μ P.symmetry g h P.incidence q x H hd
      (Finset.nonempty_iff_ne_empty.mpr hne) hz, mul_zero]
  · simp

private theorem remove_two {α : Type*} [Fintype α] [DecidableEq α] (f d : α → ℝ)
    (x y : α) (hne : x ≠ y) (hd : ∀ i, |f i| ≤ d i) :
    |(∑ i, f i) - (f x + f y)| + |f x| + |f y| ≤ ∑ i, d i := by
  let S := (Finset.univ : Finset α).erase x
  have hy : y ∈ S := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have split (v : α → ℝ) : (∑ i, v i) = (∑ i ∈ S.erase y, v i) + v y + v x := by
    rw [Finset.sum_erase_add _ _ hy, Finset.sum_erase_add _ _ (Finset.mem_univ x)]
  rw [split f, split d]
  have he : (∑ i ∈ S.erase y, f i) + f y + f x - (f x + f y) = ∑ i ∈ S.erase y, f i := by ring
  rw [he]
  have hb := (Finset.abs_sum_le_sum_abs f (S.erase y)).trans (Finset.sum_le_sum fun i _ => hd i)
  linarith only [hb, hd x, hd y]

private theorem single_sector (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (s : ι ⊕ β → Bool)
    {C₀ C G t a : ℝ} (P : Parameters μ g h C₀ C G t a) (x : β) :
    |sector μ g h s {x} - (pair μ g h s (h.left x) x + pair μ g h s (h.right x) x)| ≤
      SingleBridgeTail.nonleadingMass μ g h x := by
  classical
  have hne : ({h.left x} : Finset ι) ≠ {h.right x} := fun e =>
    P.distinct_ends x (Finset.singleton_injective e)
  have bound := remove_two (row μ g h s {x}) _ _ _ hne (row_le μ g h s {x})
  have hm : (∑ K : Finset ι, ∑ H ∈ (Finset.univ \ K).powerset, |termMean μ g h K H {x}|) =
      mass μ g h {x} := by simp only [mass, Finset.powerset_univ]
  rw [hm, BridgeRemainder.singleton_mass_eq μ g h P x,
    row_pair μ g h s P _ x (P.zero_ends x).1, row_pair μ g h s P _ x (P.zero_ends x).2] at bound
  have habs (q : ι) : |pair μ g h s q x| = |termMean μ g h {q} ∅ {x}| := by
    have hs (b : Bool) : |signOf b| = 1 := by cases b <;> norm_num [signOf]
    simp [pair, abs_mul, hs, pair_correlation μ P.symmetry g h P.incidence]
  rw [habs, habs] at bound
  unfold sector
  linarith only [bound]

omit [Fintype β] [DecidableEq β] in
private theorem sector_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) (s : ι ⊕ β → Bool) (X : Finset β) : |sector μ g h s X| ≤ mass μ g h X := by
  unfold sector mass
  rw [Finset.powerset_univ]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun K _ => row_le μ g h s X K)

theorem linear_probability_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (s : ι ⊕ β → Bool)
    {C₀ C G t a : ℝ} (P : Parameters μ g h C₀ C G t a) (m : ℕ)
    (hm : Fintype.card ι ≤ m) (hn : Fintype.card β ≤ m)
    (hat : a ≤ t) (hsize : (m:ℝ)*Truncation.mean μ t ≤ 1) :
    |(2:ℝ)^Fintype.card (ι ⊕ β) * ((sharedLaw μ).prod (privateLaw μ)).real (readout g h ⁻¹' {s}) -
      ((2:ℝ)^Fintype.card ι * Marginal.cycleProbability μ g h s +
        ∑ x, (pair μ g h s (h.left x) x + pair μ g h s (h.right x) x))| ≤
      BridgeRemainder.constant C * (m:ℝ)^2 * Truncation.mean μ t * Truncation.joint μ t a := by
  classical
  let z := sector μ g h s
  let lead := fun x => pair μ g h s (h.left x) x + pair μ g h s (h.right x) x
  let many := (Finset.univ : Finset β).powerset.filter fun X => 2 ≤ X.card
  have expansion := Reindex.sign_expansion μ g h s
  change _ = ∑ X, z X at expansion
  have marginal := Marginal.empty_sector_eq_cycle_probability μ g h s
  change z ∅ = _ at marginal
  rw [expansion, ← marginal]
  change |(∑ X, z X) - (z ∅ + ∑ x, lead x)| ≤ _
  rw [CycleFormula.sum_by_degree]
  have eq : z ∅ + (∑ x, z {x}) + (∑ X ∈ many, z X) - (z ∅ + ∑ x, lead x) =
      (∑ x, (z {x} - lead x)) + ∑ X ∈ many, z X := by rw [Finset.sum_sub_distrib]; ring
  rw [eq]
  have hs : |∑ x, (z {x} - lead x)| ≤ ∑ x, SingleBridgeTail.nonleadingMass μ g h x :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => single_sector μ g h s P x)
  have hb : |∑ X ∈ many, z X| ≤ ∑ X ∈ many, mass μ g h X :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => sector_le μ g h s X)
  exact ((abs_add_le _ _).trans (add_le_add hs hb)).trans
    (BridgeRemainder.uniform_bound μ g h P Finset.univ m hm (by simpa using hn) hat hsize)

end MostLikelyDelaunay.BlockEstimate
