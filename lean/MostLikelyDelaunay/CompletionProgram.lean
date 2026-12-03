-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CatalogueCost
import MostLikelyDelaunay.GuardCost
import MostLikelyDelaunay.FinishCost
import MostLikelyDelaunay.CompletionBudget

namespace MostLikelyDelaunay.CompletionProgram

open GridCurves FaceCost FaceCost.Code FinishCost
abbrev Input := List Point × List Point
abbrev BoxBuilder := Code Input BoxData

private def makeBoxes (build : BoxBuilder) : Code Input (List BoxData) :=
  let vertices := CatalogueCost.verticesC (left (fstC : Code (Input × FaceCatalogue.Circle) Input)) sndC
  mapWith CatalogueCost.enumerate (compose build (pair (right fstC) vertices))

private theorem boxes_val (build : BoxBuilder)
    (ok : ∀ cs vs, build.val (cs,vs) = ((PolygonBox.build cs vs).centre,(PolygonBox.build cs vs).radius))
    (ps cs : List Point) : boxes ((makeBoxes build).val (ps,cs)) = RationalCompletion.boxes ps cs := by
  change (((CatalogueCost.enumerate.val (ps,cs)).map _).map _) = _
  rw [CatalogueCost.catalogue_val,List.map_map]
  unfold RationalCompletion.boxes
  apply List.map_congr_left
  intro d _
  change CompletionBoxes.Box.mk (build.val (cs,_)).1 (build.val (cs,_)).2 = _
  rw [CatalogueCost.vertices_ok,ok]
  rfl

def assemble (sel : Selector) (ok : ∀ ps p r, sel.val (ps,p,r)=GenericPlacement.select ps.toFinset p r)
    (build : BoxBuilder) : Code Input (List Point) :=
  let padded := pair (GuardCost.guarded sel) sndC
  let data := pair fstC (makeBoxes build)
  compose CatalogueCost.dedupSites (compose (runC sel ok) (compose data padded))

theorem value (sel : Selector) (ok : ∀ ps p r, sel.val (ps,p,r)=GenericPlacement.select ps.toFinset p r)
    (build : BoxBuilder)
    (h : ∀ cs vs, build.val (cs,vs) = ((PolygonBox.build cs vs).centre,(PolygonBox.build cs vs).radius))
    (ps cs : List Point) :
    ((assemble sel ok build).val (ps,cs)).toFinset = GuardedCompletion.run ps cs := by
  let pts := (GuardCost.guarded sel).val (ps,cs)
  change (CatalogueCost.dedupSites.val (loop sel pts ((makeBoxes build).val (pts,cs)))).toFinset = _
  rw [CatalogueCost.dedup_sites,List.toFinset_dedup,loop_val _ ok,boxes_val _ h]
  dsimp only [pts]; rw [GuardCost.guarded_val _ ok]; rfl

theorem distinct (sel : Selector) (ok : ∀ ps p r, sel.val (ps,p,r)=GenericPlacement.select ps.toFinset p r)
    (build : BoxBuilder) (ps cs : List Point) :
    ((assemble sel ok build).val (ps,cs)).Nodup := by
  change (CatalogueCost.dedupSites.val _).Nodup
  rw [CatalogueCost.dedup_sites]
  exact List.nodup_dedup _

theorem bit_bound (f : Code Input (List Point)) : ∃ C k : ℕ, ∀ ps cs : List Point,
    width (f.val (ps,cs)) + f.cost (ps,cs) ≤ C*(CompletionBudget.inputBits ps cs+1)^k := by
  obtain ⟨c,k,h⟩ := f.cap.power
  refine ⟨c*4^k,k,fun ps cs => ?_⟩
  have arg := CompletionBudget.encoded_width ps cs
  let n := CompletionBudget.inputBits ps cs
  have m : width (ps,cs)+1 ≤ 4*(n+1) := by dsimp only [n]; omega
  exact ((f.valid (ps,cs)).trans (h _)).trans ((Nat.mul_le_mul_left c
    (Nat.pow_le_pow_left m k)).trans_eq (by rw [mul_pow]; ring))

end MostLikelyDelaunay.CompletionProgram
