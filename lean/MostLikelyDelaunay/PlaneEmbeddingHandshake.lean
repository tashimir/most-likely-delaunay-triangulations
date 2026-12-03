-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingPorts
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace MostLikelyDelaunay.PlaneEmbeddingHandshake

open PlaneEmbeddingPorts PlaneEmbeddingForest GridForest

def localEdges (es : Edges (Fin n)) (v : Fin n) := es.filter (fun e => key es e.1 == key es v)

private theorem counts (s : Finset (Fin n)) (ds : List (Port n)) :
    (ds.filter (fun d => decide (d.1∈s))).length = ∑ u∈s,(ds.filter (fun d => d.1==u)).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have step (u : Fin n) :
        ((d::ds).filter (fun z => z.1==u)).length=(if d.1=u then 1 else 0)+(ds.filter (fun z => z.1==u)).length := by
      by_cases eq : d.1=u <;> simp [eq,Nat.add_comm]
    simp only [step,Finset.sum_add_distrib,←ih]
    by_cases yes : d.1∈s <;> simp [yes,add_comm,eq_comm,Finset.sum_ite_eq']

private theorem both (es : Edges (Fin n)) (v : Fin n) (l : Edges (Fin n)) (sub : ∀ e∈l,e∈es) :
    (l.filter (fun e => key es e.2 == key es v)).length=(l.filter (fun e => key es e.1 == key es v)).length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have eq : key es e.1=key es e.2 := ((correct es).2.2 ..).mpr (.rel _ _ (sub e (List.mem_cons_self ..)))
    simp only [List.filter_cons,eq]
    split <;> simp [ih (fun f h => sub f (.tail _ h))]

theorem handshake (es : Edges (Fin n)) (v : Fin n) (cubic : ∀ u,(atVertex es u).length=3) :
    2*(localEdges es v).length = 3*(localVertices es v).card := by
  have H:=counts (localVertices es v) (darts es)
  have B (l : Edges (Fin n)) :
      ((l.map Prod.swap).filter (fun d => key es d.1 == key es v)).length=
      (l.filter (fun d => key es d.2 == key es v)).length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.map_cons,List.filter_cons,Prod.fst_swap]
      split <;> simp [ih]
  have M (d : Port n) : decide (d.1∈localVertices es v)=(key es d.1 == key es v) := by
    by_cases h : key es d.1 = key es v <;> simp [localVertices,h]
  have d (u : Fin n) : ((darts es).filter (fun z => z.1==u)).length=3 := cubic u
  simp only [d,Finset.sum_const,Nat.nsmul_eq_mul] at H
  simp only [M,darts,List.filter_append,List.length_append,B,both es v es (fun _ h => h)] at H
  rw [two_mul,Nat.mul_comm 3]
  exact H

theorem input_size (es : Edges (Fin n)) (cubic : ∀ u,(atVertex es u).length=3) : 3*n=2*es.length := by
  have H := counts (Finset.univ : Finset (Fin n)) (darts es)
  have d (u : Fin n) : ((darts es).filter (fun z => z.1==u)).length=3 := cubic u
  simp only [d,Finset.mem_univ,decide_true,List.filter_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at H
  simp [darts] at H
  omega

end MostLikelyDelaunay.PlaneEmbeddingHandshake
