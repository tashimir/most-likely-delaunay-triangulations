-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GridCells
import MostLikelyDelaunay.SiteBlock

namespace MostLikelyDelaunay.GridSites
open WordMachine LayoutCode CellRows SiteLocal Marks
open SiteFractions GridCells PlaneLayoutGrid PlaneLayoutDrawing

abbrev Input := Data × (Ratio × Ratio)
def batch : Op Input (MarkCells.CellOutput × SiteBlock.Output) :=
  let rs : Op Input MarkCells.CellOutput := fst.comp records
  rs.pair ((snd.pair rs).comp SiteBlock.block)

def rawInput (P : GridInput n m) (t u : Ratio) : Input :=
  ((points P,CellRows.edges P),t,u)

def anchors (D : OrthogonalVisibility.Bars n m) (t : ℚ) :=
  List.ofFn (fun v=>CycleRecords.cycleRecord t (Probability.designatedRow D v))

set_option maxRecDepth 8192 in
theorem diagram : ∃ (M : Machine) (C k : ℕ), ∀ {n m} (P : GridInput n m),
    RoutingInput.Cubic P.g → ∀ (t u : Ratio), t.2.n≠0 → u.2.n≠0 →
    let w := enc (rawInput P t u)
    let d := bars (drawing P)
    let cs := CellRealization.records d (ratio t) (ratio u)
    ∃ (rs : MarkCells.CellOutput) (out : SiteBlock.Output),
      (execute M w []).val=enc (rs,out) ∧
      rs.1.1.map (interpret (ratio t)) ++ rs.1.2.map (interpret (ratio u))=cs ∧
      rs.2.map (interpret (ratio t))=anchors d (ratio t) ∧
      out.1.map (List.map xy)=cs.map CellRealization.vertices ∧
      out.2.map (fun p=>(xy p.1,xy p.2))=(anchors d (ratio t)).map (fun c=>
        (GeometryLabels.site c 3,CellRealization.rotate c.dir (CellRealization.fourth c.shape c.t))) ∧
      (execute M w []).val.length + (execute M w []).cost ≤ C*(w.length+1)^k := by
  obtain ⟨C,k,time⟩:=WordMachine.cost batch.tm
  refine ⟨batch.tm,C,k,?_⟩
  intro n m P cubic t u ht hu w d cs
  let rs:=records.val (points P,CellRows.edges P)
  have ⟨rc,rm⟩ := GridCells.canonical P cubic (ratio t) (ratio u)
  change rs.2.map (interpret (ratio t))=anchors d (ratio t) at rm
  have ⟨vc,vm⟩ := SiteBlock.block_val t u rs ht hu
  have run := batch.run (rawInput P t u)
  change (execute batch.tm w []).val=enc (rs,SiteBlock.block.val ((t,u),rs)) at run
  refine ⟨rs,SiteBlock.block.val ((t,u),rs),run,rc,rm,vc.trans ?_,vm.trans ?_,?_⟩
  · exact congrArg (List.map CellRealization.vertices) rc
  · have eq := congrArg (List.map (fun c:CellRealization.Cell=>
      (GeometryLabels.site c 3,CellRealization.rotate c.dir (CellRealization.fourth c.shape c.t)))) rm
    simpa only [List.map_map,Function.comp_def] using eq
  · simpa using time w []

end MostLikelyDelaunay.GridSites
