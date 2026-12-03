-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.RepeatedMachine

namespace MostLikelyDelaunay.MarkInvariant

open DictTables GeometryFieldCost RepeatedMachine GridCurves
open scoped DictPrimitives

private def markFromContour (c : Config) (xs : List Point) (r : BarOutline.Grid × List BarOutline.Grid) : Mark :=
  (rowData.val (((c,xs),([],[])),0,r)).2

private theorem block_marks (sh : ShapeData) (xs : List Point) (c : Config) :
    (oneBlock.val ((c,xs),sh)).2 = (sh.1.map Prod.snd).map (markFromContour c xs) := by
  change (sh.1.map (fun r=>rowData.val (((c,xs),sh),r))).map Prod.snd=_
  rw [List.map_map,List.map_map]
  rfl

theorem prepared_marks {a b : ShapeData} (hr : a.1.map Prod.snd = b.1.map Prod.snd)
    (xs : List Point) (r : ℚ) (scales : List DictConfigs.Triple) :
    (DictPrepare.run a xs r scales).val.2=(DictPrepare.run b xs r scales).val.2 := by
  let cfg := DictConfigs.configs.val (r,scales)
  change ((cfg.map (fun c=>oneBlock.val ((c,xs),a))).map Prod.snd).flatten =
    ((cfg.map (fun c=>oneBlock.val ((c,xs),b))).map Prod.snd).flatten
  simp only [List.map_map,Function.comp_def,block_marks,hr]

theorem cell_count {a b : RepeatedMachine.Early}
    (hsc : a.scales=b.scales) (hr : a.shape.1.map Prod.snd=b.shape.1.map Prod.snd)
    (hb : a.shape.2=b.shape.2) : (cellCount a).val=(cellCount b).val := by
  have rowLength:=congrArg (fun ls : List (BarOutline.Grid × List BarOutline.Grid) =>
    (ls.map (fun x => x.2.length)).sum) hr
  simp only [List.map_map,Function.comp_def] at rowLength
  change a.scales.length*((CycleHeader.rows a.shape.1).val+a.shape.2.length)=
    b.scales.length*((CycleHeader.rows b.shape.1).val+b.shape.2.length)
  rw [CycleHeader.rows_exact,CycleHeader.rows_exact,hsc,hb,rowLength]

theorem finish_coordinates (F : SingleSchedule.Constants) {a b : RepeatedMachine.Early}
    (hm : a.m=b.m) (hcap : a.cap=b.cap) (hh : a.h=b.h) (hsc : a.scales=b.scales)
    (hg : a.geo=b.geo) (hr : a.shape.1.map Prod.snd=b.shape.1.map Prod.snd)
    (hb : a.shape.2=b.shape.2) :
    (RepeatedMachine.finish F a).val.1=(RepeatedMachine.finish F b).val.1 := by
  have count:=cell_count hsc hr hb
  have hi : paramInput a=paramInput b := by
    rw [paramInput_eq,paramInput_eq,hm,hcap,hh,count,hg]
  have params : (parameters F a).val=(parameters F b).val := by
    unfold parameters
    rw [hi]
  have marks : (tables a).val.2=(tables b).val.2 := by
    unfold tables
    rw [hg,hsc]
    exact prepared_marks hr ..
  change GeometryMarkedProgram.program.val
    ((a.geo.2,(tables a).val.2,(parameters F a).val.1),(parameters F a).val.2) =
    GeometryMarkedProgram.program.val
    ((b.geo.2,(tables b).val.2,(parameters F b).val.1),(parameters F b).val.2)
  rw [hg,params,marks]

end MostLikelyDelaunay.MarkInvariant
