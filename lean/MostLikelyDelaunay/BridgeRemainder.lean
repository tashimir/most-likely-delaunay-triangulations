-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.FixedBridges
import MostLikelyDelaunay.LeadingBridge
import MostLikelyDelaunay.SingleBridgeTail

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.BridgeRemainder

open BlockLaw Selection

private theorem split_cycle_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → Finset ι → ℝ) :
    (∑ I : Finset ι, ∑ K ∈ I.powerset, f K (I \ K)) =
      ∑ K : Finset ι, ∑ H ∈ (Finset.univ \ K).powerset, f K H := by
  classical
  have split (I : Finset ι) :
      (∑ K ∈ I.powerset, f K (I \ K)) = ∑ K : Finset ι, if K ⊆ I then f K (I \ K) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext K
    simp
  simp_rw [split]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K _
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun I _ => I \ K)
  · intro I _
    apply Finset.mem_powerset.mpr
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  · intro I hI J hJ heq
    have e := congrArg (fun S => S ∪ K) heq
    simpa only [Finset.sdiff_union_of_subset (Finset.mem_filter.mp hI).2,
      Finset.sdiff_union_of_subset (Finset.mem_filter.mp hJ).2] using e
  · intro H hH
    have hd : Disjoint H K := Finset.disjoint_left.mpr fun _ hh hk =>
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hH hh)).2 hk
    exact ⟨H ∪ K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩,
      Finset.union_sdiff_cancel_right hd⟩
  · intro _ _
    rfl

theorem reindex_expansion {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (f : Finset ι → Finset ι → Finset β → ℝ) :
    (∑ A ∈ (Finset.univ : Finset (ι ⊕ β)).powerset, ∑ K ∈ A.toLeft.powerset,
      f K (A.toLeft \ K) A.toRight) =
    ∑ X ∈ Finset.univ.powerset, ∑ K ∈ Finset.univ.powerset,
      ∑ H ∈ (Finset.univ \ K).powerset, f K H X := by
  classical
  simp only [Finset.powerset_univ]
  let v (p : Finset ι × Finset β) := ∑ K ∈ p.1.powerset, f K (p.1 \ K) p.2
  change (∑ A : Finset (ι ⊕ β), v (Finset.sumEquiv.toEquiv A)) = _
  trans (∑ a : Finset ι × Finset β, v a)
  · exact Equiv.sum_comp Finset.sumEquiv.toEquiv v
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun X _ => split_cycle_sum (fun K H => f K H X))

open FixedBridges SingleBridgeTail Truncation

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

noncomputable def remainder (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) (S : Finset β) : ℝ :=
  (∑ x ∈ S, nonleadingMass μ g h x) + ∑ X ∈ S.powerset with 2 ≤ X.card, mass μ g h X

noncomputable def constant (C : ℝ) : ℝ :=
  (128*C^2)*(12*C)*Real.exp (12*C) + 256*C^3 +
    (128*C^2)^2 * Real.exp (128*C^2 + 12*C)

private theorem exp_m1_le {y Y : ℝ} (hy : 0 ≤ y) (hY : y ≤ Y) :
    Real.exp y - 1 ≤ y * Real.exp Y := by
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
  exact (show Real.exp y - 1 ≤ y * Real.exp y by linarith only [h1]).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hY) hy)

theorem uniform_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) {C₀ C G t s : ℝ}
    (P : Parameters μ g h C₀ C G t s) (S : Finset β) (m : ℕ)
    (hm : Fintype.card ι ≤ m) (hmB : S.card ≤ m)
    (hst : s ≤ t) (hsize : (m:ℝ)*mean μ t ≤ 1) :
    remainder μ g h S ≤ constant C * (m:ℝ)^2 * mean μ t * joint μ t s := by
  let a := mean μ t
  let w := joint μ t s
  let e := 128*C^2
  let d := 12*C
  let b := 256*C^3
  have hC : 0 ≤ C := zero_le_one.trans P.one_le_C
  have ha : 0 ≤ a := mean_nonneg μ P.nonneg_t
  have hw : 0 ≤ w := joint_nonneg μ P.nonneg_t P.nonneg_s
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hexp : Real.exp (d*m*a)-1 ≤ d*m*a*Real.exp d := by
    apply exp_m1_le (by positivity)
    calc
      _ = d*((m:ℝ)*a) := by ring
      _ ≤ d*1 := mul_le_mul_of_nonneg_left hsize hd
      _ = d := mul_one _
  have per (x : β) : nonleadingMass μ g h x ≤ e*w*(d*m*a*Real.exp d) + b*w*a :=
    (nonleading_bound μ g h P x m hm).trans (add_le_add
      (mul_le_mul_of_nonneg_left hexp (mul_nonneg he hw)) (le_refl _))
  have hnm : (S.card:ℝ) ≤ (m:ℝ) := by exact_mod_cast hmB
  have hm2 : (m:ℝ) ≤ (m:ℝ)^2 := by
    cases m with
    | zero => simp
    | succ n =>
      have hn : 1 ≤ (n.succ:ℝ) := by exact_mod_cast Nat.succ_pos n
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)
  have hsingle : (∑ x ∈ S, nonleadingMass μ g h x) ≤
      (e*d*Real.exp d+b)*(m:ℝ)^2*a*w := by
    calc
      _ ≤ ∑ _x ∈ S, (e*w*(d*m*a*Real.exp d) + b*w*a) := Finset.sum_le_sum (fun x _ => per x)
      _ = ((S.card:ℝ)*m)*(e*d*Real.exp d*a*w) + S.card*(b*w*a) := by simp; ring
      _ ≤ ((m:ℝ)*m)*(e*d*Real.exp d*a*w) + (m:ℝ)^2*(b*w*a) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnm (Nat.cast_nonneg _)) (by positivity)
        · exact mul_le_mul_of_nonneg_right (hnm.trans hm2) (by positivity)
      _ = _ := by ring
  unfold remainder
  apply (add_le_add hsingle (many_uniform_remainder μ g h P S m hm hmB hst hsize)).trans_eq
  dsimp only [e, d, b, w, a, constant]
  ring

theorem singleton_mass_eq [Fintype β] (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) {C₀ C G t s : ℝ}
    (P : Parameters μ g h C₀ C G t s) (x : β) :
    mass μ g h {x} = nonleadingMass μ g h x + |termMean μ g h {h.left x} ∅ {x}| +
      |termMean μ g h {h.right x} ∅ {x}| := by
  classical
  let l := h.left x
  let r := h.right x
  let W := fun K : Finset ι =>
    ∑ H ∈ (Finset.univ \ K).powerset, |termMean μ g h K H {x}|
  let outside := fun K : Finset ι => ∃ i ∈ K, i ≠ l ∧ i ≠ r
  have hcomp : (Finset.univ.powerset.filter fun K : Finset ι => ¬outside K) = ({l,r} : Finset ι).powerset := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    change (¬∃ i ∈ K, i ≠ l ∧ i ≠ r) ↔ K ⊆ {l,r}
    constructor
    · intro hn i hi
      by_contra hnr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnr
      exact hn ⟨i,hi,hnr⟩
    · rintro hk ⟨i,hi,hl,hr⟩
      have hj := hk hi
      simp [hl,hr] at hj
  have hlr : l ∉ ({r} : Finset ι) := by simpa [l,r] using P.distinct_ends x
  have hs (q : ι) (hq : g.field q = 0) : W {q} = |termMean μ g h {q} ∅ {x}| := by
    unfold W
    apply Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
    intro H hH hne
    have hd : Disjoint {q} H := Finset.disjoint_left.mpr fun _ hi hHi =>
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hH hHi)).2 hi
    rw [LeadingBridge.single_correction_main_zero μ P.symmetry g h P.incidence q x H hd
      (Finset.nonempty_iff_ne_empty.mpr hne) hq, abs_zero]
  have h0 : W ∅ = 0 := uncovered_zero μ P.symmetry g h P.incidence ∅ {x} (by simp)
  change (∑ K ∈ Finset.univ.powerset, W K) =
    (((∑ K ∈ Finset.univ.powerset with outside K, W K) + W {l,r}) + _) + _
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.powerset) outside W, hcomp]
  rw [Finset.sum_powerset_insert hlr]
  have singleSum (f : Finset ι → ℝ) : ∑ K ∈ ({r} : Finset ι).powerset, f K = f ∅ + f {r} := by
    simpa using Finset.sum_powerset_insert (Finset.notMem_empty r) f
  rw [singleSum W, singleSum (fun K => W (insert l K))]
  simp [h0, hs l (P.zero_ends x).1, hs r (P.zero_ends x).2, l, r, add_comm, add_left_comm, add_assoc]

end MostLikelyDelaunay.BridgeRemainder
