-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CompletionTheorem

namespace MostLikelyDelaunay.CompletionOrder
open GridCurves FaceCost.Code

def faceBox (ps cs : List Point) (d : FaceCatalogue.Circle) : FinishCost.BoxData :=
  FaceCost.pack (PolygonBox.build cs (RationalCompletion.vertices ps d))

theorem coordinates (ps cs : List Point) :
    let g:=GuardedCompletion.guarded ps cs
    CompletionTheorem.output ps cs=
      (FinishCost.loop FaceCost.selectC g ((FaceCatalogue.catalogue g cs).map (faceBox g cs))).dedup := by
  let g:=(GuardCost.guarded FaceCost.selectC).val (ps,cs)
  let vert:=CatalogueCost.verticesC (left (fstC : FaceCost.Code ((List Point×List Point)×FaceCatalogue.Circle)
    (List Point×List Point))) sndC
  let bs:=(CatalogueCost.enumerate.val (g,cs)).map (fun d=>FaceCost.boxCode.val (cs,vert.val ((g,cs),d)))
  change CatalogueCost.dedupSites.val (FinishCost.loop FaceCost.selectC g bs)=_
  rw [CatalogueCost.dedup_sites]
  have boxes : bs=(FaceCatalogue.catalogue g cs).map (faceBox g cs) := by
    dsimp only [bs]
    rw [CatalogueCost.catalogue_val]
    apply List.map_congr_left
    intro d _
    rw [FaceCost.boxCode_val]
    change FaceCost.pack (PolygonBox.build cs ((CatalogueCost.verticesC _ _).val ((g,cs),d)))=_
    rw [CatalogueCost.vertices_ok];rfl
  rw [boxes,show g=GuardedCompletion.guarded ps cs from GuardCost.guarded_val _ FaceCost.selectC_val ps cs]

end MostLikelyDelaunay.CompletionOrder
