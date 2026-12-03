-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.Preprocessing
import MostLikelyDelaunay.Specification

namespace MostLikelyDelaunay.Ready
open SingleSchedule Reduction CandidateTemplate Probability GeometryLabels
open GraphShape Specification Preprocessing RadialCorrectness MeasureTheory

attribute [local irreducible] Preprocessing.prepare Enumerated.sites Enumerated.table GraphShape.template
  SingleSchedule.bound SingleGuard.geometric SingleConcreteChart.answer GridSparseLabels.names

def coords (Q : Instance) := List.ofFn Q.centres

theorem agrees (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (V : Valid F ν μ) (g : Graph) :
    (prepare F g.raw).val=(List.ofFn (semantic F g).centres,dictionary F g) := by
  change _=(coords (semantic F g),_)
  by_cases h : g.raw=[]
  · simp only [prepare,semantic,dictionary,ite_eq_left h]
    rfl
  · let A:=template g
    have hn : (GridSparseLabels.names g.raw).length≠0:=mt (no_vertices _).1 h
    let v : Fin (GridSparseLabels.names g.raw).length:=⟨0,Nat.pos_of_ne_zero hn⟩
    obtain ⟨hb,_,b,_⟩:=V.block g.raw A g.degree g.simple v
    let q : Cells A.D:=.inl ⟨v,marked A.D A.contacts v⟩
    have nonempty:=((chart A b q).vertex 0).isLt
    have length_pos : 0<(Enumerated.sites g.raw (bound F g.raw)).length := by omega
    simp only [semantic,dictionary,ite_eq_right h]
    exact canonical g V.exponent_pos V.c_pos V.tail_pos h length_pos hb

end MostLikelyDelaunay.Ready
