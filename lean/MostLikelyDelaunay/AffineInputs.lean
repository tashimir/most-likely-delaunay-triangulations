-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.TypeClassifier
import MostLikelyDelaunay.QuantilePlane

namespace MostLikelyDelaunay.AffineInputs
open IncirclePolynomial QuantileProduct QuantilePredicates StabilityFaces

noncomputable def locations {m n : ℕ} (e : Fin m ≃ Fin n × Fin 2) (c : Sites (Fin n))
    (v : Fin n→Fin 2→Point) (x : Fin m→ℝ) (j : Fin n) : Point :=
  ((c j).1+x (e.symm (j,0))*(v j 0).1+x (e.symm (j,1))*(v j 1).1,
   (c j).2+x (e.symm (j,0))*(v j 0).2+x (e.symm (j,1))*(v j 1).2)

theorem measurable {m n : ℕ} (e : Fin m ≃ Fin n × Fin 2) (c : Sites (Fin n))
    (v : Fin n→Fin 2→Point) : Measurable (locations e c v) := by
  unfold locations
  fun_prop

private theorem unchanged {d : ℕ} (i k : Fin (d+1)) (h : k≠i) (y : Fin d→ℝ) (u : ℝ) :
    insert i u y k=insert i 0 y k := by
  rcases i.eq_self_or_eq_succAbove k with rfl|⟨j,rfl⟩
  · exact (h rfl).elim
  · simp [QuantileProduct.insert]

theorem line {d n : ℕ} (e : Fin (d+1) ≃ Fin n × Fin 2) (c : Sites (Fin n))
    (v : Fin n→Fin 2→Point) (i : Fin (d+1)) (y : Fin d→ℝ) (u : ℝ) :
    let p:=locations e c v (insert i 0 y)
    let t:=(e i).1
    locations e c v (insert i u y)=Function.update p t (moving (p t) (v t (e i).2) u) := by
  dsimp only
  funext j
  have other (a : Fin n) (b : Fin 2) (h : (a,b)≠e i) : e.symm (a,b)≠i := by
    intro eqn;exact h ((e.symm_apply_eq).1 eqn)
  by_cases eq : j=(e i).1
  · subst j
    rw [Function.update_self]
    rcases ht : e i with ⟨vertex,axis⟩
    have co : ∀ b : Fin 2, b≠axis → e.symm (vertex,b)≠i := fun b hb=>other vertex b
      (by rw [ht];exact fun h=>hb (congrArg Prod.snd h))
    have own : e.symm (vertex,axis)=i := e.symm_apply_eq.mpr ht.symm
    rcases (show axis=0 ∨ axis=1 by fin_cases axis <;> decide) with rfl|rfl
    · have off := unchanged i _ (co 1 (by decide)) y u
      unfold QuantileProduct.insert at off
      simp [locations,moving,own,off,QuantileProduct.insert,add_assoc,add_comm,add_left_comm]
    · have off := unchanged i _ (co 0 (by decide)) y u
      unfold QuantileProduct.insert at off
      simp [locations,moving,own,off,QuantileProduct.insert]
  · rw [Function.update_of_ne eq]
    have off (b : Fin 2) : e.symm (j,b)≠i := other j b (fun h=>eq (congrArg Prod.fst h))
    simp only [locations,unchanged i _ (off 0) y u,unchanged i _ (off 1) y u]

end MostLikelyDelaunay.AffineInputs
