-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

namespace MostLikelyDelaunay
namespace Score

open scoped Sym2

variable {V : Type*}

noncomputable section

def internalEdges (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact S.sym2.filter (· ∈ G.edgeSet)

theorem pair_mem_internalEdges_iff (G : SimpleGraph V) (S : Finset V) (u v : V) :
    s(u, v) ∈ internalEdges G S ↔ (u ∈ S ∧ v ∈ S) ∧ G.Adj u v := by
  classical
  simp [internalEdges, SimpleGraph.mem_edgeSet]

def Independent (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def MaximumIndependent (G : SimpleGraph V) (S : Finset V) : Prop :=
  Independent G S ∧ ∀ T : Finset V, Independent G T → T.card ≤ S.card

def score (G : SimpleGraph V) (α : ℝ) (S : Finset V) : ℝ :=
  α * (S.card : ℝ) - ((internalEdges G S).card : ℝ)

theorem internalEdges_of_independent (G : SimpleGraph V) {S : Finset V}
    (hS : Independent G S) : internalEdges G S = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [pair_mem_internalEdges_iff]
    rintro ⟨⟨hu, hv⟩, huv⟩
    exact hS u hu v hv huv

theorem erase_endpoint_gain [DecidableEq V] (G : SimpleGraph V) (α : ℝ)
    {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) :
    score G α S + (1 - α) ≤ score G α (S.erase u) := by
  classical
  have hsub : internalEdges G (S.erase u) ⊆ internalEdges G S := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [pair_mem_internalEdges_iff]
      rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb⟩, hab⟩
  have hneq : internalEdges G (S.erase u) ≠ internalEdges G S := by
    intro heq
    have hmem : s(u, v) ∈ internalEdges G (S.erase u) := by
      rw [heq, pair_mem_internalEdges_iff]
      exact ⟨⟨hu, hv⟩, huv⟩
    exact Finset.notMem_erase _ _ ((pair_mem_internalEdges_iff _ _ _ _).mp hmem).1.1
  have hedge : (internalEdges G (S.erase u)).card + 1 ≤ (internalEdges G S).card :=
    Finset.card_lt_card (lt_of_le_of_ne hsub hneq)
  have hedgeR : ((internalEdges G (S.erase u)).card : ℝ) + 1 ≤
      ((internalEdges G S).card : ℝ) := by exact_mod_cast hedge
  have hcard : ((S.erase u).card : ℝ) + 1 = (S.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hu
  unfold score
  rw [← hcard]
  linarith

theorem larger_independent_gain (G : SimpleGraph V) {α : ℝ} (hα : 0 ≤ α)
    {S T : Finset V} (hS : Independent G S) (hT : Independent G T)
    (hlt : S.card < T.card) : score G α S + α ≤ score G α T := by
  have hn : (S.card : ℝ) + 1 ≤ (T.card : ℝ) := by exact_mod_cast hlt
  simp only [score, internalEdges_of_independent G hS, internalEdges_of_independent G hT,
    Finset.card_empty, Nat.cast_zero, sub_zero]
  simpa [mul_add] using mul_le_mul_of_nonneg_left hn hα

theorem improvement_of_not_maximum (G : SimpleGraph V) {α : ℝ}
    (hlo : 1 / 5 ≤ α) (hhi : α ≤ 4 / 5) {S : Finset V}
    (hbad : ¬ MaximumIndependent G S) :
    ∃ T : Finset V, score G α S + 1 / 5 ≤ score G α T := by
  classical
  by_cases hS : Independent G S
  · have h : ¬ ∀ T : Finset V, Independent G T → T.card ≤ S.card :=
      fun hmax => hbad ⟨hS, hmax⟩
    push Not at h
    obtain ⟨T, hT, hlt⟩ := h
    obtain hgain := larger_independent_gain G (by linarith : 0 ≤ α) hS hT hlt
    exact ⟨T, by linarith⟩
  · unfold Independent at hS
    push Not at hS
    obtain ⟨u, hu, v, hv, huv⟩ := hS
    obtain hgain := erase_endpoint_gain G α hu hv huv
    exact ⟨S.erase u, by linarith⟩

theorem maximizes_iff [Fintype V] (G : SimpleGraph V) {α : ℝ}
    (hlo : 1 / 5 ≤ α) (hhi : α ≤ 4 / 5) (S : Finset V) :
    (∀ T : Finset V, score G α T ≤ score G α S) ↔ MaximumIndependent G S := by
  classical
  have sound : ∀ A : Finset V, (∀ T : Finset V, score G α T ≤ score G α A) →
      MaximumIndependent G A := by
    intro A hbest
    by_contra h
    obtain ⟨T, hT⟩ := improvement_of_not_maximum G hlo hhi h
    linarith [hbest T]
  refine ⟨sound S, ?_⟩
  intro hS
  obtain ⟨A, _, hA⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (score G α) Finset.univ_nonempty
  have hbest : ∀ T : Finset V, score G α T ≤ score G α A := fun T => hA T (Finset.mem_univ T)
  have hopt := sound A hbest
  have hcard : A.card = S.card := le_antisymm (hS.2 A hopt.1) (hopt.2 S hS.1)
  have heq : score G α A = score G α S := by
    simp only [score, internalEdges_of_independent G hopt.1, internalEdges_of_independent G hS.1,
      hcard]
  exact fun T => (hbest T).trans_eq heq

theorem gap_to_every_maximum [Fintype V] (G : SimpleGraph V) {α : ℝ}
    (hlo : 1 / 5 ≤ α) (hhi : α ≤ 4 / 5) {S M : Finset V}
    (hbad : ¬ MaximumIndependent G S) (hM : MaximumIndependent G M) :
    score G α S + 1 / 5 ≤ score G α M := by
  obtain ⟨T, hT⟩ := improvement_of_not_maximum G hlo hhi hbad
  exact hT.trans ((maximizes_iff G hlo hhi M).mpr hM T)

end
end Score
end MostLikelyDelaunay
