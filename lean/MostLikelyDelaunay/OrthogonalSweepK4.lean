-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.OrthogonalSweepDrawing

namespace MostLikelyDelaunay.OrthogonalSweep.K4

open OrthogonalVisibility RoutingInput VisibilityOutline

def graph (e : Fin 6) : Fin 4 × Fin 4 :=
  match e with
  | 0 => (0,1) | 1 => (0,2) | 2 => (0,3)
  | 3 => (1,2) | 4 => (1,3) | 5 => (2,3)

def sweep : Schedule 4 6 where
  row := id
  low e := (graph e).1
  high e := (graph e).2
  events v := match v with
    | 0 => ⟨[],[],[2,1,0],[]⟩
    | 1 => ⟨[2,1],[0],[3,4],[]⟩
    | 2 => ⟨[2],[1,3],[5],[4]⟩
    | 3 => ⟨[],[2,5,4],[],[]⟩
  ports v := match v with
    | 0 => (0,1,2)
    | 1 => (0,3,4)
    | 2 => (1,3,5)
    | 3 => (2,4,5)

theorem complete : ∀ u v : Fin 4, u≠v ↔ ∃ e, graph e=(u,v) ∨ graph e=(v,u) := by decide
theorem cubic : Cubic graph := by unfold Cubic; decide
theorem certified : Scheduled sweep graph := by
  constructor
  · exact fun _ => .inl ⟨rfl,rfl⟩
  · exact fun _ _ h => h
  · decide
  · change Valid [] [] [_ ,_ ,_ ,_]
    simp [Valid,pre,post,sweep]
  · unfold touches port
    decide
  · unfold touches
    decide
  · decide

theorem output : Clear (drawing sweep) ∧ Represents (drawing sweep) graph ∧
    DegreeThree (drawing sweep) :=
  ⟨(embedding certified).1,(embedding certified).2,degree_preserved (embedding certified).2 cubic⟩

end MostLikelyDelaunay.OrthogonalSweep.K4
