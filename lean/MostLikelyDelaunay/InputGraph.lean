-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GridRawContactGeometry
import MostLikelyDelaunay.ConstantDecoding
import MostLikelyDelaunay.GridForestGraph

namespace MostLikelyDelaunay.InputGraph
open GridEdgeListProducer GridSparseLabels PlaneEmbeddingForest OrthogonalVisibility RoutingInput
open scoped Sym2

private theorem fibre (f : Fin m → Fin n) (v : Fin n) :
    (Finset.univ.filter fun e => f e=v).card=(VisibilityOutline.ends f v).length := by
  have h : (VisibilityOutline.ends f v).toFinset=Finset.univ.filter (fun e => f e=v) := by
    ext i; simp [VisibilityOutline.ends]
  rw [←h]
  exact List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)

theorem incidence (es : List (Port n)) (D : Bars n es.length) (rep : Represents D es.get)
    (simple : (darts es).Nodup) (cubic : Cubic es.get) :
    ConstantDecoding.Incidence (GridForest.graph es) D.low D.high := by
  obtain ⟨loopless,unique⟩:=GridDiskPacked.simple_edges es simple
  have pair (e : Fin es.length) : s(D.low e,D.high e)=s((es.get e).1,(es.get e).2) :=
    Sym2.eq_iff.mpr (rep e)
  have endsAdj (e : Fin es.length) : (GridForest.graph es).Adj (es.get e).1 (es.get e).2 :=
    GridForest.adj_mem.mpr ⟨loopless e,Or.inl (es.get_mem e)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    rcases rep e with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    · exact endsAdj e
    · exact (endsAdj e).symm
  · intro i j e
    by_contra diff
    rcases Sym2.eq_iff.mp ((pair i).symm.trans (e.trans (pair j))) with h|h
    · exact (unique i j diff).1 (Prod.ext h.1 h.2)
    · exact (unique i j diff).2 (Prod.ext h.1 h.2)
  · intro u v h
    rcases (GridForest.adj_mem.mp h).2 with f|f
    all_goals
      obtain ⟨i,lt,hi⟩:=List.mem_iff_getElem.mp f
      let e : Fin es.length:=⟨i,lt⟩
      refine ⟨e,(pair e).trans ?_⟩
    · change s((es[i]).1,(es[i]).2)=_
      rw [hi]
    · change s((es[i]).1,(es[i]).2)=_
      rw [hi]; exact Sym2.eq_swap
  · intro v
    rw [fibre,fibre,Nat.add_comm]
    exact degree_preserved rep cubic v

end MostLikelyDelaunay.InputGraph
