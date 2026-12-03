-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.QuantilePlane
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

namespace MostLikelyDelaunay.SliceIndices
open Finset

noncomputable section

def subsets {n : ℕ} (t : Fin n) (k : ℕ) :=
  (univ.erase t).powersetCard k

def index {n : ℕ} (t : Fin n) (k : ℕ) : ↥(subsets t k) ≃ Fin ((n-1).choose k) :=
  Finset.equivFinOfCardEq (by rw [subsets,card_powersetCard,card_erase_of_mem (mem_univ t)]; simp)

def labels {n : ℕ} (t : Fin n) (k : ℕ) (i : Fin ((n-1).choose k)) : Finset (Fin n) :=
  ((index t k).symm i).val

theorem spec {n : ℕ} (t : Fin n) (k : ℕ) (i : Fin ((n-1).choose k)) :
    t ∉ labels t k i ∧ (labels t k i).card=k := by
  have h := mem_powersetCard.mp ((index t k).symm i).property
  exact ⟨fun ht => Finset.notMem_erase t univ (h.1 ht),h.2⟩

theorem hit {n : ℕ} (t : Fin n) (s : Finset (Fin n)) (k : ℕ) (ht : t∉s) (h : s.card=k) :
    ∃ i, labels t k i=s := by
  have sub : s ⊆ univ.erase t := by
    intro v hv
    exact mem_erase.mpr ⟨fun e => ht (e ▸ hv),mem_univ _⟩
  let a : ↥(subsets t k) := ⟨s,mem_powersetCard.mpr ⟨sub,h⟩⟩
  exact ⟨index t k a, by simp [labels,a]⟩

private theorem pair_exists {n : ℕ} (t : Fin n) (i : Fin ((n-1).choose 2)) :
    ∃ p : Fin n × Fin n, p.1≠p.2 ∧ labels t 2 i={p.1,p.2} := by
  obtain ⟨a,b,ab,h⟩ := card_eq_two.mp (spec t 2 i).2
  exact ⟨(a,b),ab,h⟩

def pair {n : ℕ} (t : Fin n) (i : Fin ((n-1).choose 2)) := (pair_exists t i).choose

theorem pair_spec {n : ℕ} (t : Fin n) (i : Fin ((n-1).choose 2)) :
    let x := pair t i
    x.1≠x.2 ∧ labels t 2 i={x.1,x.2} := (pair_exists t i).choose_spec

private theorem triple_exists {n : ℕ} (t : Fin n) (i : Fin ((n-1).choose 3)) :
    ∃ p : Fin n × Fin n × Fin n, p.1≠p.2.1 ∧ p.1≠p.2.2 ∧ p.2.1≠p.2.2 ∧
      labels t 3 i={p.1,p.2.1,p.2.2} := by
  obtain ⟨a,b,c,ab,ac,bc,h⟩ := card_eq_three.mp (spec t 3 i).2
  exact ⟨(a,b,c),ab,ac,bc,h⟩

def triple {n : ℕ} (t : Fin n) (i : Fin ((n-1).choose 3)) := (triple_exists t i).choose

theorem triple_spec {n : ℕ} (t : Fin n) (i : Fin ((n-1).choose 3)) :
    let x := triple t i
    x.1≠x.2.1 ∧ x.1≠x.2.2 ∧ x.2.1≠x.2.2 ∧ labels t 3 i={x.1,x.2.1,x.2.2} :=
  (triple_exists t i).choose_spec

end
end MostLikelyDelaunay.SliceIndices
