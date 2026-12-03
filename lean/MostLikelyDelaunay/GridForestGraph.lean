-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GridForest
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace MostLikelyDelaunay.GridForest

open SimpleGraph

variable {V : Type*}

def graph : Edges V → SimpleGraph V
  | [] => ⊥
  | e::es => graph es ⊔ SimpleGraph.edge e.1 e.2

theorem adj_mem {es : Edges V} {x y : V} :
    (graph es).Adj x y ↔ x≠y ∧ ((x,y)∈es ∨ (y,x)∈es) := by
  induction es with
  | nil => simp [graph]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    simp only [graph,sup_adj,edge_adj,ih,List.mem_cons,Prod.mk.injEq]
    grind

theorem graph_reachable {es : Edges V} {x y : V} : (graph es).Reachable x y ↔ Reach es x y := by
  constructor
  · intro walk
    obtain ⟨p⟩ := walk
    induction p with
    | nil => exact .refl _
    | cons adj _ ih =>
      obtain h|h := (adj_mem.mp adj).2
      · exact .trans _ _ _ (.rel _ _ h) ih
      · exact .trans _ _ _ (.symm _ _ (.rel _ _ h)) ih
  · intro path
    induction path with
    | rel u v h =>
      by_cases eq : u=v
      · subst v; exact .refl _
      · exact (adj_mem.mpr ⟨eq,Or.inl h⟩).reachable
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k

theorem forest_acyclic {es : Edges V} (hf : Forest es) : (graph es).IsAcyclic := by
  induction hf with
  | nil => exact isAcyclic_bot
  | join e es _ disc ih =>
    exact IsAcyclic.sup_edge_of_not_reachable (fun h => disc (graph_reachable.mp h)) ih

theorem spanning_forest [DecidableEq V] (es : Edges V) :
    (graph (splitEdges es).tree).IsAcyclic ∧
    ∀ x y, (graph (splitEdges es).tree).Reachable x y ↔ (graph es).Reachable x y :=
  ⟨forest_acyclic (correct es).1,fun x y => graph_reachable.trans ((spanning es x y).trans graph_reachable.symm)⟩

end MostLikelyDelaunay.GridForest
