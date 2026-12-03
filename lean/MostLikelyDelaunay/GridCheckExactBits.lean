-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCheckExact
import MostLikelyDelaunay.GridDrawingCheckBits

namespace MostLikelyDelaunay.GridDrawingCheckBits
open GridCurves GridDrawingCheck PlaneLayoutGrid PlaneLayoutGridTables FaceCost FaceCost.Code

theorem recognizes (P : GridInput n m) : program.val (input P)=true ↔ meetsOnlyAtEnds P := by
  refine ⟨accepted P,fun flat => ?_⟩
  let rows := mapWith (sndC : Code Input (List Entry)) segment
  let row (i : Fin m) : Segment := ((i.val:ℚ),pt P (P.g i).1,pt P (P.g i).2)
  have fromList {r : Segment} (hr : r∈rows.val (input P)) : ∃ i,r=row i := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨i,segment_val P i⟩
  change (((rows.val (input P)).product (rows.val (input P))).map pairTest.val).all id=true
  apply List.all_eq_true.mpr
  intro bit hit
  obtain ⟨⟨l,r⟩,both,rfl⟩ := List.mem_map.mp hit
  obtain ⟨i,rfl⟩ := fromList (List.mem_product.mp both).1
  obtain ⟨j,rfl⟩ := fromList (List.mem_product.mp both).2
  have checkOK := (exact_check P).2 flat
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checkOK i (List.mem_finRange _)) j (List.mem_finRange _))
  change (if decide ((i.val:ℚ)=j.val) then true else _)=true
  rcases h with same|g
  · subst j; simp
  · split
    · rfl
    · apply (good_val ..).2 g

end MostLikelyDelaunay.GridDrawingCheckBits
