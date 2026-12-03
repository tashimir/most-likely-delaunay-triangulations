-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDrawingCheck
import Mathlib.Data.List.Nodup

namespace MostLikelyDelaunay.GridInstance

open PlaneLayoutGrid GridDrawingCheck ContactLayoutFromDrawing

def data (points : List (ℕ × ℕ)) (edges : List (Fin points.length × Fin points.length))
    (different : points.Nodup) (proper : edges.all (fun e => decide (e.1≠e.2))=true) :
    GridInput points.length edges.length where
  g := edges.get
  x v := (points.get v).1
  y v := (points.get v).2
  distinct _ _ eq := different.get_inj_iff.mp (by simpa using eq)
  loopless e := of_decide_eq_true (List.all_eq_true.mp proper _ (List.get_mem edges e))

theorem accepted (points : List (ℕ × ℕ)) (edges : List (Fin points.length × Fin points.length))
    (different : points.Nodup) (proper : edges.all (fun e => decide (e.1≠e.2))=true)
    (checkOK : check (data points edges different proper)=true) :
    meetsOnlyAtEnds (data points edges different proper) := certifies _ checkOK

end MostLikelyDelaunay.GridInstance
