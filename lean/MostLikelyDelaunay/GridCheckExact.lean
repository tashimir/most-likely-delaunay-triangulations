-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCheckCollinear

namespace MostLikelyDelaunay.GridDrawingCheck
open PlaneLayoutGrid

theorem endpoints_distinct (P : GridInput n m) (i : Fin m) :
    pt P (P.g i).1 ≠ pt P (P.g i).2 := by
  intro eq
  apply P.loopless i
  apply P.distinct
  apply Prod.ext
  · have h := congrArg Prod.fst eq
    change (P.x (P.g i).1 : ℚ) = P.x (P.g i).2 at h
    exact_mod_cast h
  · have h := congrArg Prod.snd eq
    change (P.y (P.g i).1 : ℚ) = P.y (P.g i).2 at h
    exact_mod_cast h

theorem exact_check (P : GridInput n m) : check P=true ↔ meetsOnlyAtEnds P := by
  refine ⟨certifies P,fun planar => List.all_eq_true.mpr (fun i _ => List.all_eq_true.mpr (fun j _ => ?_))⟩
  apply decide_eq_true
  by_cases eq : i=j
  · exact .inl eq
  · apply Or.inr
    apply (good_iff (endpoints_distinct P i) (endpoints_distinct P j)).2
    intro s t hs hs' ht ht' eq'
    exact planar i j eq s t hs hs' ht ht' (congrArg Prod.fst eq') (congrArg Prod.snd eq')

end MostLikelyDelaunay.GridDrawingCheck
