-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.AmpGeometryRows

namespace MostLikelyDelaunay.AmpGeometryMarks
open LayoutCode BinaryOps MarkCells SiteFractions Marks
open SiteMarks (oneBlock one_exact shifted)
open SiteFields GeomTable
open AmpGeometryRows (indexedEntries)

def allMarks : Op (((ℕ×ℕ)×N)×List Tagged) (List RawMark) :=
  ((fst.R.pair snd).pair (fst.L.comp indexedEntries)).comp oneBlock.flatE

theorem mark_list (r : N) (ts : List Tagged) (cap reps : ℕ) :
    allMarks.val (((cap,reps),r),ts)=(List.ofFn fun i : Fin (table (key cap reps)).length=>
      (i.val,(table (key cap reps)).get i)).flatMap (fun b=>oneBlock.val ((r,ts),b)) := by
  change (indexedEntries.val (cap,reps)).flatMap (fun b=>oneBlock.val ((r,ts),b))=_
  rw [AmpGeometryRows.tagged]

theorem canonical {raw : List GridEdgeListProducer.Arc} (A : CandidateTemplate.Template raw)
    (ts : List Tagged) (cap reps : ℕ) (ids : ∀ t : ℚ,ts.map (interpret t)=List.ofFn
      (fun v=>CycleRecords.cycleRecord t (Probability.designatedRow A.D v))) :
    let code:=key cap reps
    let r:=Separate.radius (p raw code) (c raw code)
    let out:=allMarks.val (((cap,reps),⟨r⟩),ts)
    out.map mark=Marked.marks A code ∧ ∀ b∈out,validMark b := by
  dsimp only
  let code:=key cap reps
  let r:=Separate.radius (p raw code) (c raw code)

  have win (v) : Probability.window A.D (Probability.marked A.D A.contacts v)=
      Probability.designatedRow A.D v := by unfold Probability.marked;exact Probability.recover ..
  rw [mark_list]
  constructor
  · rw [List.map_flatMap,Marked.marks]
    let blocks:=List.ofFn (id : GeomTemplate.Block code→_)
    change (List.ofFn _).flatMap _=blocks.flatMap _
    rw [show (List.ofFn fun i : Fin (table code).length=>(i.val,(table code).get i))=
      blocks.map (fun i=>(i.val,(table code).get i)) by simp [blocks,List.map_ofFn],List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    rw [(one_exact ⟨r⟩ ts i.val ((table code).get i)).1]
    let f : CellRealization.Cell → GeometryFieldCost.Mark := fun c=>
      (shifted ((r+2)*i.val) c,GeomTemplate.field i)
    change ts.map (fun q=>f (interpret (GeomTemplate.t i) q))=_
    rw [show ts.map (fun q=>f (interpret (GeomTemplate.t i) q))=
      (ts.map (interpret (GeomTemplate.t i))).map f by rw [List.map_map];rfl,ids,List.map_ofFn]
    congr 1;funext v
    change f (CycleRecords.cycleRecord (GeomTemplate.t i) (Probability.designatedRow A.D v))=_
    rw [←win v]
    change (shifted ((r+2)*i.val) _,_)= (GeometryAssembly.moveCell r i _,_)
    simp [shifted,GeometryAssembly.moveCell,Marked.markedCell,Probability.actualCell]
  · intro b hb
    obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hb
    exact (one_exact ⟨r⟩ ts i.1 i.2).2 b hi

end MostLikelyDelaunay.AmpGeometryMarks
