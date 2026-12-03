-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LineExact
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

noncomputable section

namespace MostLikelyDelaunay.LineProposition

open LineDensity LinePath LineExact MeasureTheory

def SymmetricAt {n} (d : Vector n) (a : ℝ) :=
  ∃ τ : Equiv.Perm (Fin n), ∀ i, d (τ i)=2*a-d i

theorem symmetric_pairs {n} {d : Vector n} {a : ℝ} (hd : Monotone d) (hs : SymmetricAt d a) :
    ∀ i, d i.rev+d i=2*a := by
  obtain ⟨τ,h⟩ := hs
  let u := d ∘ Fin.revPerm
  let w := fun i=>2*a-d i
  have hu : Antitone u := fun _ _ le=>hd (Fin.rev_le_rev.mpr le)
  have hw : Antitone w := fun _ _ le=>sub_le_sub_left (hd le) _
  have same : d ∘ τ=w := funext h
  have p := (Fin.revPerm.ofFn_comp_perm d).trans (τ.ofFn_comp_perm d).symm
  rw [same] at p
  have eq : List.ofFn u=List.ofFn w := p.eq_of_pairwise' (r:=(· ≥ ·))
    (List.pairwise_ofFn.mpr (fun _ _ h=>hu h.le)) (List.pairwise_ofFn.mpr (fun _ _ h=>hw h.le))
  have := List.ofFn_injective eq
  intro i
  have e := congrFun this i
  change d i.rev=2*a-d i at e
  linarith

theorem relabel_order {n} (d : Vector n) {v : NNReal} (hv : v≠0) (ρ τ : Equiv.Perm (Fin n)) :
    orderProbability (d ∘ ρ) v τ = orderProbability d v (τ.trans ρ) := by
  rw [order_integral _ hv,order_integral _ hv]; rfl

theorem relabel_path {n} (hn : 2≤n) (d : Vector n) {v : NNReal} (hv : v≠0) (ρ τ : Equiv.Perm (Fin n)) :
    probability (d ∘ ρ) v τ = probability d v (τ.trans ρ) := by
  rw [probability_eq hn,probability_eq hn,relabel_order _ hv,relabel_order _ hv]; rfl

@[simp] theorem cancel {n} (π ρ : Equiv.Perm (Fin n)) : (π.trans ρ.symm).trans ρ=π :=
  Equiv.ext fun i=>ρ.apply_symm_apply (π i)

theorem approximation {n} (hn : 2≤n) (d : Vector n) {v : NNReal} (hv : v≠0)
    (ρ : Equiv.Perm (Fin n)) (sorted : Monotone (d ∘ ρ)) (π : Equiv.Perm (Fin n)) :
    probability d v π/2 ≤ probability d v ρ := by
  have h := half hn (d ∘ ρ) sorted hv (π.trans ρ.symm)
  simpa [relabel_path hn d hv] using h

theorem symmetric_optimal {n} (hn : 2≤n) (d : Vector n) {v : NNReal} (hv : v≠0)
    (ρ : Equiv.Perm (Fin n)) (sorted : Monotone (d ∘ ρ)) {a : ℝ} (h : SymmetricAt d a) (π : Equiv.Perm (Fin n)) :
    probability d v π ≤ probability d v ρ := by
  obtain ⟨τ,hs⟩ := h
  have symmetric' : SymmetricAt (d ∘ ρ) a := ⟨(ρ.trans τ).trans ρ.symm,fun i=>by simpa using hs (ρ i)⟩
  have bound := symmetric hn (d ∘ ρ) sorted a (symmetric_pairs sorted symmetric') hv (π.trans ρ.symm)
  simpa [relabel_path hn d hv] using bound

theorem four_optimal (d : Vector 4) {v : NNReal} (hv : v≠0)
    (ρ : Equiv.Perm (Fin 4)) (sorted : Monotone (d ∘ ρ)) (π : Equiv.Perm (Fin 4)) :
    probability d v π ≤ probability d v ρ := by
  have bound := four (d ∘ ρ) sorted hv (π.trans ρ.symm)
  simpa [relabel_path (n:=4) (by decide) d hv] using bound

end MostLikelyDelaunay.LineProposition

end
