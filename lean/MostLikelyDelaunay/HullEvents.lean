-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullGeometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Maps.Proper.Basic

namespace MostLikelyDelaunay.HullEvents

open Set IncirclePolynomial

variable {I X : Type*} [Fintype I] [TopologicalSpace X]

private theorem weights (p : I → Point) (z : Point) :
    z ∈ convexHull ℝ (Set.range p) ↔
      ∃ t : I → Icc (0:ℝ) 1, (∑ i, (t i:ℝ))=1 ∧ (∑ i,(t i:ℝ) • p i)=z := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨S,w,nn,one,hit⟩
    let u (i:I) : ℝ := if i∈S then w i else 0
    have bounded (i:I) : u i ∈ Icc (0:ℝ) 1 := by
      by_cases h : i∈S
      · simp only [u,h,ite_true,mem_Icc]
        exact ⟨nn i h,one ▸ Finset.single_le_sum nn h⟩
      · simp [u,h]
    refine ⟨fun i=>⟨u i,bounded i⟩,?_,?_⟩
    · simpa [u,← Finset.sum_filter] using one
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ one] at hit
      simpa [u,ite_smul,←Finset.sum_filter] using hit
  · rintro ⟨t,one,hit⟩
    exact ⟨Finset.univ,fun i=>(t i:ℝ),fun i _=>(t i).property.1,one,
      (Finset.affineCombination_eq_linear_combination _ _ _ one).trans hit⟩

theorem hull_graph_closed (p : I → X → Point) (hp : ∀ i,Continuous (p i))
    (q : X → Point) (hq : Continuous q) :
    IsClosed {x : X | q x ∈ convexHull ℝ (range (fun i=>p i x))} := by
  let K := I → Icc (0:ℝ) 1
  let R : Set (K × X) := {u | (∑ i,((u.1 i:ℝ)))=1 ∧ (∑ i,(u.1 i:ℝ) • p i u.2)=q u.2}
  have tr (i:I) : Continuous (fun u : K × X => (u.1 i:ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  have hR : IsClosed R := by
    apply IsClosed.inter
    · exact isClosed_eq (continuous_finsetSum _ (fun i _=>tr i)) continuous_const
    · exact isClosed_eq (continuous_finsetSum _ (fun i _=>(tr i).smul ((hp i).comp continuous_snd))) (hq.comp continuous_snd)
  have eq : Prod.snd '' R = {x : X | q x ∈ convexHull ℝ (range (fun i=>p i x))} := by
    ext x
    change (∃ z ∈ R, z.2=x) ↔ q x ∈ convexHull ℝ _
    rw [weights]
    constructor
    · rintro ⟨⟨t,x⟩,hz,rfl⟩; exact ⟨t,hz⟩
    · rintro ⟨t,ht⟩; exact ⟨⟨t,x⟩,ht,rfl⟩
  rw [←eq]
  exact isClosedMap_snd_of_compactSpace _ hR

theorem cap_event (a b : Point) :
    MeasurableSet {z : Point × Point | z.2 ∈ convexHull ℝ ({a,b,z.1}:Set Point)} := by
  let p : Fin 3 → (Point × Point) → Point := ![fun _=>a, fun _=>b, Prod.fst]
  have hp (i:Fin 3) : Continuous (p i) := by
    fin_cases i
    exacts [continuous_const,continuous_const,continuous_fst]
  have r (x : Point × Point) : range (fun i=>p i x) = ({a,b,x.1}:Set Point) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩; fin_cases i <;> simp [p]
    · rintro (rfl | rfl | rfl)
      exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩]
  simpa only [r] using (hull_graph_closed p hp Prod.snd continuous_snd).measurableSet

theorem labels_event [DecidableEq I] (S : Finset I) :
    MeasurableSet {x : I→Point | ∀ i, (i∈S ↔ x i ∉ convexHull ℝ (range (fun j : {j:I // j ≠ i}=> x j)))} := by
  classical
  rw [show {x : I→Point | ∀ i, (i∈S ↔ x i ∉ convexHull ℝ (range (fun j : {j:I // j ≠ i}=> x j)))} =
    ⋂ i, {x : I→Point | i∈S ↔ x i ∉ convexHull ℝ (range (fun j : {j:I // j ≠ i}=> x j))} by ext; simp]
  apply MeasurableSet.iInter
  intro i
  have h := (hull_graph_closed (fun (j:{j:I // j≠i}) (x:I→Point)=>x j) (fun j=>continuous_apply (j:I))
    (fun x=>x i) (continuous_apply i)).measurableSet
  by_cases hi : i ∈ S
  · simp only [hi,true_iff]; exact h.compl
  · simp only [hi,false_iff,not_not]; exact h

end MostLikelyDelaunay.HullEvents
