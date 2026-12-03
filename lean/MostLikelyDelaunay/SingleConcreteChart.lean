-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.Mode
import MostLikelyDelaunay.CandidateTemplate
import MostLikelyDelaunay.GeometryTransfer

set_option maxHeartbeats 1000000

namespace MostLikelyDelaunay.SingleConcreteChart
open CandidateTemplate Probability Enumerated GeometryLabels
open CellRealization GridEdgeListProducer

def locate (xs : List GridCurves.Point) (c : Cell) (inside : ∀ i,site c i∈xs)
    (i : Fin 4) : Label xs := ⟨xs.idxOf (site c i),List.idxOf_lt_length_of_mem (inside i)⟩

theorem locate_eq {xs : List GridCurves.Point} {c : Cell} (inside : ∀ i,site c i∈xs)
    (ch : Chart xs c) (nd : xs.Nodup) (i : Fin 4) :
    locate xs c inside i=ch.vertex i := Fin.ext (GeometryTransfer.labels_correct ch nd i)

variable {raw : List Arc} (A : Template raw)

theorem inside (b : Block cap) (q : Cells A.D) (i : Fin 4) :
    site (cell A b q) i∈Enumerated.sites raw cap := by
  rw [←(chart A b q).reads]
  exact List.get_mem ..

def vertex (b : Block cap) (q : Cells A.D) (i : Fin 4) : Label (Enumerated.sites raw cap) :=
  locate _ (cell A b q) (inside A b q) i

theorem correct (b : Block cap) (q : Cells A.D) (i : Fin 4) :
    vertex A b q i=(chart A b q).vertex i :=
  locate_eq (inside A b q) (chart A b q) (spec A cap).1 i

def answer (order : List (Block cap)) (T : Finset (Finset (Label (Enumerated.sites raw cap)))) :=
  Mode.answer raw order A.contacts (vertex A) T

theorem answer_eq (order : List (Block cap)) (T : Finset (Finset (Label (Enumerated.sites raw cap)))) :
    answer A order T = Mode.answer raw order A.contacts (fun b q => (chart A b q).vertex) T := by
  unfold answer
  rw [funext (fun b : Block cap => funext (fun q : Cells A.D => funext (correct A b q)))]

end MostLikelyDelaunay.SingleConcreteChart
