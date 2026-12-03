-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GridFinal
import MostLikelyDelaunay.OrderedGrid

namespace MostLikelyDelaunay.CyclicOrders
open GridEdgeListProducer WordMachine BuildCircuit PlaneEmbeddingForest
open CompileLists (pack)
open CompilePair (pairWord)
open CompileUnary (tally)
open PackedBase (table bank coord)
open GridComponentSeparation (Table)

abbrev Entry (n : ℕ) := Component n × PlaneEmbeddingXor.Row (n+1)
def entry (e : Entry n) := pairWord (VertexContour.piece e.1) (EliminationRows.wire (n+1) e.2)
def rotation (e : Entry n) := PlaneEmbeddingProducer.output e.2 e.1
def rotations := (input.R.apply Rotation.machine).machine

private abbrev draw := OrderedGrid.draw
def machine := ((input.L.pair (input.apply (MapEnv.machine rotations))).apply draw.machine).machine

theorem flip_vectors (xs : List (Entry n)) (unique : ∀ e∈xs,(PlaneEmbeddingSplice.nodes e.1).Nodup)
    (ok : ∀ e∈xs,∃ d, (arcRows (rotation e)).head?=some d ∧ ∃ M,let c:=collar n (rotation e) d
        GridDiskPeel.Disk d.1 d.2 c.2.1 c.1 [d.1,c.2.2,d.2] M) :
    ∃ tables : List Table, (xs.map rotation).mapM (component n)=some tables ∧
      (execute machine (pairWord (tally n) (pack entry xs)) []).val=
        pairWord (pack RotationModel.encoding (xs.map rotation))
          (pack (fun v : Fin n=>(((combine tables 0).lookup v.val).map coord).getD []) (List.finRange n)) := by
  let localtable (e : Entry n):=(component n (rotation e)).getD []
  let es:=xs.attach
  have locals (e : {e // e∈xs}) :
      component n (rotation e.val)=some (localtable e.val) ∧
      (execute GridLocal.machine (pairWord (tally n) (RotationModel.encoding (rotation e.val))) []).val=
        table (localtable e.val) := by
    obtain ⟨d,head,M,disk⟩:=ok e.val e.property
    obtain ⟨c,found,phys⟩:=GridLocal.from_rotation n _ d head M disk
    have wire : LayoutCode.enc (n,rotation e.val)=
        pairWord (tally n) (RotationModel.encoding (rotation e.val)) := rfl
    rw [wire] at phys
    simpa only [localtable,found,Option.getD_some] using And.intro (rfl : some c=some c) phys
  have sequence (ys : List {e // e∈xs}) : (ys.map (fun e=>rotation e.val)).mapM (component n)=some (ys.map (fun e=>localtable e.val)) := by
    induction ys with
    | nil=>rfl
    | cons e tail ih=>simp only [List.map_cons,List.mapM_cons,(locals e).1,ih];rfl
  have rep {β : Type} (f : Entry n→β) (code : β→Word) :
      pack (fun e : {e // e∈xs}=>code (f e.val)) es=pack code (xs.map f) := by
    have names : es.map Subtype.val=xs := List.unattach_attach
    let emit:=fun e : Entry n=>TMRegisterScan.record (code (f e))
    calc
      _ = (es.map Subtype.val).flatMap emit := (List.flatMap_map ..).symm
      _ = xs.flatMap emit := congrArg (·.flatMap emit) names
      _ = _ := by simp [emit,pack,List.flatMap_map,Function.comp_def]
  have convert (e : {e // e∈xs}) :
      (execute rotations (pairWord (tally n) (entry e.val)) []).val=RotationModel.encoding (rotation e.val) := by
    rw [rotations,Wire.correct,val_apply]
    have h:input.R.val (pairWord (tally n) (entry e.val))=entry e.val:=proj false ..
    rw [h]
    exact Rotation.exact_output _ _ (unique _ e.property)
  have maps {α β : Type} (a : Entry n→α) (b : Entry n→β) (ca : α→Word) (cb : β→Word) (m : Machine)
      (h : ∀ e : {e // e∈xs}, (execute m (pairWord (tally n) (ca (a e.val))) []).val=cb (b e.val)) :
      (execute (MapEnv.machine m) (pairWord (tally n) (pack ca (xs.map a))) []).val=pack cb (xs.map b) := by
    have r:=MapEnv.exact_map (fun (_:Unit)=>tally n) (fun e : {e // e∈xs}=>ca (a e.val))
      (fun e : {e // e∈xs}=>cb (b e.val)) (fun _ e=>e) m (fun _ e=>h e) () es
    change (execute (MapEnv.machine m) (pairWord (tally n)
      (pack (fun e : {e // e∈xs}=>ca (a e.val)) es)) []).val=
      pack (fun e : {e // e∈xs}=>cb (b e.val)) (es.map id) at r
    rw [List.map_id,rep,rep] at r
    exact r
  have ro:=maps id rotation entry RotationModel.encoding rotations convert
  simp only [List.map_id] at ro
  have lo:=maps rotation localtable RotationModel.encoding table GridLocal.machine (fun e=>(locals e).2)
  refine ⟨xs.map localtable,by simpa [es] using sequence es,?_⟩
  rw [machine,Wire.correct,val_apply,val_pair,val_apply,val_input,ro,draw.correct]
  simp only [draw,OrderedGrid.draw,val_pair,val_apply,Wire.L,Wire.R,val_side,val_input,proj,ite_true,Bool.false_eq_true,ite_false,lo]
  exact congrArg (pairWord _) (Packed.lookups n _)

theorem bit_polynomial : ∃ C d : ℕ,∀ w : Word,
    (execute machine w []).val.length+(execute machine w []).cost≤C*(w.length+1)^d := by
  obtain ⟨C,d,h⟩:=WordMachine.cost machine
  exact ⟨C,d,fun w=>by simpa using h w []⟩

open BitGridInputEmbedding GridDiskPacked GridForest

private def inputOrders := (input.L.apply Dimension.machine).pair
  (input.apply (Components.machine Rotations.machine))
def bothFromEdges := ((input.apply FromEdges.data).apply (inputOrders.apply draw.machine).machine).machine

theorem certified (raw : List (ℕ×ℕ)) (k : ℕ)
    (cubic : ∀ u∈GridSparseLabels.names raw,((raw++raw.map Prod.swap).filter (fun e=>e.1==u)).length=3)
    (simple : (raw++raw.map Prod.swap).Nodup)
    (planar : ∀ v∈roots (GridSparseLabels.encoded raw),Spherical (GridSparseLabels.encoded raw) v) :
    let es:=GridSparseLabels.encoded raw
    ∃ (rs : Fin (GridSparseLabels.names raw).length→Rotation) (out : Output es),
      (∀ v∈roots es, GridEdgeListProducer.rotation es v=some (rs v)) ∧ compute es=some out ∧
      (execute bothFromEdges (ClassesEncoding.encode raw k) []).val=
        pairWord (pack (fun v=>RotationModel.encoding (rs v)) (roots es))
          (pack coord (List.ofFn fun i=>(out.grid.x i,out.grid.y i))) ∧
      out.grid.g=es.get ∧ PlaneLayoutGrid.meetsOnlyAtEnds out.grid ∧
      ∀ i,out.grid.x i<2^(30*raw.length+4) ∧ out.grid.y i<2^(30*raw.length+4) := by
  let es:=GridSparseLabels.encoded raw
  have degree:=GridSparseLabels.input_degree raw cubic
  have simple':=GridSparseLabels.input_simple raw simple
  let rs:=fun v=>(GridEdgeListProducer.rotation es v).getD []
  have hp (v) : GridEdgeListProducer.rotation es v=some (rs v) ∧
      (execute Rotations.machine (RotationAssembly.word es v) []).val=RotationModel.encoding (rs v) := by
    obtain ⟨r,hr,h⟩:=Rotations.orders es v degree
    simpa only [rs,hr,Option.getD_some] using And.intro (rfl : some r=some r) h
  have first:=Components.each Rotations.machine es degree
    (fun v=>RotationModel.encoding (rs v)) (fun v _=>(hp v).2)
  obtain ⟨out,ok,positions⟩:=OrderedGrid.canonical es degree simple' planar
  refine ⟨rs,out,fun v _=>(hp v).1,ok,?_,out.labels,out.planar,?_⟩
  · have dims : input.L.val (FromEdges.dataWord es)=ForestWalk.tape ForestFromEdges.vertex es:=proj true _ _
    rw [bothFromEdges,Wire.correct,val_apply,val_apply,val_input,FromEdges.canonical_data,Wire.correct,
      val_apply,inputOrders,val_pair,val_apply,val_apply,val_input]
    change (execute draw.machine (pairWord
      (execute Dimension.machine (input.L.val (FromEdges.dataWord es)) []).val
      (execute _ (FromEdges.dataWord es) []).val) []).val=_
    rw [dims,Dimension.vertices es degree,first]
    exact positions
  · have size:=(GridSparseLabels.compact raw).2
    have pw:=Nat.pow_le_pow_right (by decide : 0<2)
      (show 15*(GridSparseLabels.names raw).length+4≤30*raw.length+4 by omega)
    intro i
    obtain ⟨x,y⟩:=compute_width es out ok i
    exact ⟨x.trans_le pw,y.trans_le pw⟩

theorem certified_time : ∃ C d : ℕ,∀ w : Word,
    (execute bothFromEdges w []).val.length+(execute bothFromEdges w []).cost≤C*(w.length+1)^d := by
  obtain ⟨C,d,h⟩:=WordMachine.cost bothFromEdges
  exact ⟨C,d,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.CyclicOrders
