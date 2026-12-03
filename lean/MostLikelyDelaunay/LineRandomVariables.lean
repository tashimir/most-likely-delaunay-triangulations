-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LineAdjacency
import MostLikelyDelaunay.RationalGaussianPath
import Mathlib.Probability.Independence.Basic

noncomputable section

namespace MostLikelyDelaunay.LineRandomVariables

open MeasureTheory ProbabilityTheory LineDensity LinePath LineAdjacency LineProposition
open SortedGaussianPath LineSortingBits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

theorem joint_law {X : Fin n → Ω → ℝ} {d : Vector n} {v : NNReal}
    (laws : ∀ i, HasLaw (X i) (gaussianReal (d i) v) P) (ind : iIndepFun X P) :
    HasLaw (fun ω i=>X i ω) (joint d v) P where
  aemeasurable := AEMeasurable.of_eval (fun i=>(laws i).aemeasurable)
  map_eq := by
    rw [iIndepFun.map_fun_eq_pi_map (fun i=>(laws i).aemeasurable) ind]
    exact congrArg Measure.pi (funext (fun i=>(laws i).map_eq))

theorem edge_probability {X : Fin n → Ω → ℝ} {d : Vector n} {v : NNReal}
    (hn : 2≤n) (laws : ∀ i, HasLaw (X i) (gaussianReal (d i) v) P) (ind : iIndepFun X P)
    (π : Equiv.Perm (Fin n)) :
    P.real {ω | (fun i=>X i ω)∈geometricEvent π}=probability d v π := by
  have meas : MeasurableSet (geometricEvent π) := by
    rw [geometric_event hn]
    exact (measurable_event _).union (measurable_event _)
  exact ((joint_law laws ind).measureReal_eq (p:=fun x=>x∈geometricEvent π) meas).trans
    (geometric_probability hn _ _ π)

theorem sorted_real_means {X : Fin n → Ω → ℝ} {d : Vector n} {v : NNReal}
    (hn : 2≤n) (hv : v≠0) (laws : ∀ i, HasLaw (X i) (gaussianReal (d i) v) P)
    (ind : iIndepFun X P) (ρ : Equiv.Perm (Fin n)) (orderedMeans : Monotone (d ∘ ρ)) :
    let p := fun π => P.real {ω | (fun i=>X i ω)∈geometricEvent π}
    (∀ π, p π/2≤p ρ) ∧ (∀ a, SymmetricAt d a → ∀ π, p π≤p ρ) := by
  dsimp only
  simp only [edge_probability hn laws ind]
  exact ⟨LineProposition.approximation hn d hv ρ orderedMeans,
    fun _ h => symmetric_optimal hn d hv ρ orderedMeans h⟩

def edgeRows (π : Equiv.Perm (Fin n)) : List (ℕ × ℕ) :=
  List.ofFn (fun k : Fin (n-1) =>
    ((π ⟨k.val,by omega⟩).val,(π ⟨k.val+1,by omega⟩).val))

private theorem table_length [NeZero n] (d : Fin n→ℚ) : (ordered d).length=n := by
  simpa [ordered,records] using (solves (records d)).1.length_eq

private theorem get_label [NeZero n] (d : Fin n→ℚ) (i : Fin n) :
    (permutation d i).val=((ordered d)[i.val]'(by rw [table_length]; exact i.isLt)).2 := by
  have hl : i.val<(labels d).length := by simp [labels,table_length d]
  change ((labels d)[i.val]'hl).val=_
  have read : (labels d)[i.val]'hl=label ((ordered d)[i.val]'(by rw [table_length]; exact i.isLt)) := List.getElem_map (label (n:=n))
  rw [read]
  simp only [label,Fin.ofNat]
  have mem := List.getElem_mem (l:=ordered d) (n:=i.val) (by rw [table_length]; exact i.isLt)
  have h := (solves (records d)).1.mem_iff.mp mem
  obtain ⟨j,eq⟩ := List.mem_ofFn.mp h
  have small : ((ordered d)[i.val]'(by rw [table_length]; exact i.isLt)).2<n := by
    rw [←eq]; exact j.isLt
  exact Nat.mod_eq_of_lt small

theorem written_edges [NeZero n] (d : Fin n→ℚ) : (links (ordered d)).1=edgeRows (permutation d) := by
  rw [links_value]
  apply List.ext_getElem
  · simp [edgeRows,table_length]
  · intro k h₁ h₂
    simp only [List.getElem_zipWith,List.getElem_tail,edgeRows,List.getElem_ofFn]
    rw [get_label,get_label]

def hasEdges (edges : List (ℕ × ℕ)) (x : Vector n) :=
  Function.Injective x ∧ ∀ a b : Fin n, edge x a b ↔ (a.val,b.val)∈edges ∨ (b.val,a.val)∈edges

private theorem member_rows (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    ((π a).val,(π b).val)∈edgeRows π ↔ a.val+1=b.val := by
  constructor
  · intro h
    obtain ⟨k,eq⟩ := List.mem_ofFn.mp h
    have l : π ⟨k.val,by omega⟩=π a := Fin.ext (congrArg Prod.fst eq)
    have r : π ⟨k.val+1,by omega⟩=π b := Fin.ext (congrArg Prod.snd eq)
    have ls := congrArg Fin.val (π.injective l)
    have rs := congrArg Fin.val (π.injective r)
    change k.val=a.val at ls
    change k.val+1=b.val at rs
    omega
  · intro h
    let k : Fin (n-1) := ⟨a.val,by omega⟩
    apply List.mem_ofFn.mpr
    refine ⟨k,?_⟩
    have r : (⟨k.val+1,by dsimp [k]; omega⟩ : Fin n)=b := Fin.ext h
    change ((π a).val,(π ⟨k.val+1,_⟩).val)=_
    rw [r]

theorem edgeRows_event (π : Equiv.Perm (Fin n)) (x : Vector n) :
    hasEdges (edgeRows π) x ↔ x∈geometricEvent π := by
  refine and_congr_right fun _=>?_
  constructor
  · intro h a b
    simpa only [member_rows,consecutive] using h (π a) (π b)
  · intro h a b
    obtain ⟨a,rfl⟩ := π.surjective a; obtain ⟨b,rfl⟩ := π.surjective b
    simpa only [member_rows,consecutive] using h a b

def outputProbability (X : Fin n→Ω→ℝ) (d : Fin n→ℚ) :=
  P.real {ω | hasEdges (links (ordered d)).1 (fun i=>X i ω)}

theorem output_eq [NeZero n] (hn : 2≤n) (X : Fin n→Ω→ℝ) (d : Fin n→ℚ) {v : NNReal}
    (laws : ∀ i, HasLaw (X i) (gaussianReal (d i) v) P) (ind : iIndepFun X P) :
    outputProbability (P:=P) X d = probability (fun i=>(d i : ℝ)) v (permutation d) := by
  unfold outputProbability
  simp only [written_edges,edgeRows_event]
  exact edge_probability hn laws ind _

theorem approximation [NeZero n] (hn : 2≤n) (X : Fin n→Ω→ℝ) (d : Fin n→ℚ) {v : NNReal}
    (hv : v≠0) (laws : ∀ i, HasLaw (X i) (gaussianReal (d i) v) P) (ind : iIndepFun X P)
    (π : Equiv.Perm (Fin n)) :
    P.real {ω | hasEdges (edgeRows π) (fun i=>X i ω)}/2 ≤ outputProbability (P:=P) X d := by
  simp only [edgeRows_event,edge_probability hn laws ind,output_eq hn X d laws ind]
  exact (RationalGaussianPath.guarantees hn d hv).1 π

theorem symmetric_exact [NeZero n] (hn : 2≤n) (X : Fin n→Ω→ℝ) (d : Fin n→ℚ) {v : NNReal}
    (hv : v≠0) (laws : ∀ i, HasLaw (X i) (gaussianReal (d i) v) P) (ind : iIndepFun X P)
    {a : ℝ} (symm : SymmetricAt (fun i=>(d i : ℝ)) a) (π : Equiv.Perm (Fin n)) :
    P.real {ω | hasEdges (edgeRows π) (fun i=>X i ω)} ≤ outputProbability (P:=P) X d := by
  simp only [edgeRows_event,edge_probability hn laws ind,output_eq hn X d laws ind]
  exact (RationalGaussianPath.guarantees hn d hv).2.1 a symm π

theorem four_exact (X : Fin 4→Ω→ℝ) (d : Fin 4→ℚ) {v : NNReal}
    (hv : v≠0) (laws : ∀ i, HasLaw (X i) (gaussianReal (d i) v) P) (ind : iIndepFun X P)
    (π : Equiv.Perm (Fin 4)) :
    P.real {ω | hasEdges (edgeRows π) (fun i=>X i ω)} ≤ outputProbability (P:=P) X d := by
  simp only [edgeRows_event,edge_probability (n:=4) (by decide) laws ind,output_eq (n:=4) (by decide) X d laws ind]
  exact RationalGaussianPath.exact_four d hv π

end MostLikelyDelaunay.LineRandomVariables

end
