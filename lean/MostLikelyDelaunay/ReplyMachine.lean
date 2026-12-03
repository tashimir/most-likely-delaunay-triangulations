-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.Parse
import MostLikelyDelaunay.Checker
import MostLikelyDelaunay.DictGrid
import MostLikelyDelaunay.GuardNative
import MostLikelyDelaunay.CellFromEdges

namespace MostLikelyDelaunay.ReplyMachine
open WordMachine ClassesEncoding SingleSchedule LayoutCode
open BuildCircuit ExtractTypes BinaryOps
open CellRows (points edges)

def dictionary (F : Constants) (d : ℕ) : Machine := Compose.machine
  (PrecisionWords.mk FrontDictionary.sparseNames CellFromEdges.drawTape)
  (DictGrid.grid F d).tm

theorem dictionary_ok (F : Constants) (d : ℕ) (w : Word) (hw : Legal w) :
    ∃ bs : List Block,(execute (dictionary F d) w []).val=enc bs ∧
      bs.map bval=(RepeatedConstruction.prepare F d (decode w).val.1).val.2 := by
  let g : GraphShape.Graph:=⟨(decode w).val.1,hw.1,hw.2.1,hw.2.2⟩
  let ns:=(GridSparseLabels.names g.raw).map N.mk
  obtain ⟨out,_,hc,b,draw⟩:=CellFromEdges.decoded_drawing w hw
  let x := (ns,points out.grid,edges out.grid)
  refine ⟨(DictGrid.grid F d).val x,?_,?_⟩
  · rw [dictionary,Compose.exact_result,PrecisionWords.mk_ok,
      FrontDictionary.names_from_edges,←Parse.binary_list,draw]
    exact (DictGrid.grid F d).run x
  · apply DictGrid.grid_value F d g out.grid hc (by unfold GraphShape.template; exact b)
    simp [ns,List.map_map,Function.comp_def]

private def inputFields (F : Constants) (d : ℕ) : Wire :=
  (((input.R.apply Parse.faceMachine).pair (input.L.apply Parse.edgeMachine)).pair
    (input.L.apply (dictionary F d))).pair (input.L.apply Parse.threshold)

private theorem packed (F : Constants) (d : ℕ) (w r : Word) {fs : List DecoderBits.Face} {bs : List Block}
    (ok : (FaceWire.decode r).val=some fs) (dict : (execute (dictionary F d) w []).val=enc bs) :
    (inputFields F d).val (CompilePair.pairWord w r)=
    enc (((fs.map Groups.fbin,(decode w).val.1.map Groups.ebin),bs),N.mk (decode w).val.2) := by
  simp only [inputFields,val_pair,val_apply,Wire.L,Wire.R,val_side,val_input,proj,
    Bool.false_eq_true,ite_false,ite_true,Parse.faces_ok r ok,Parse.edges_ok,
    dict,Parse.threshold_ok]
  rfl

private theorem decodedFaces (fs : List DecoderBits.Face) : (fs.map Groups.fbin).map fval=fs := by
  simp [List.map_map,Function.comp_def,fval]

private theorem decodedEdges (es : List GridEdgeListProducer.Arc) : (es.map Groups.ebin).map evalEdge=es := by
  simp [List.map_map,Function.comp_def,evalEdge]

def validMachine (F : Constants) (d : ℕ) : Machine :=
  ForestWalkCore.feed CompilePair.join ((inputFields F d).apply Checker.check.tm).machine

theorem parsed (F : Constants) (d : ℕ) (w r : Word) (hw : Legal w) {fs}
    (ok : (FaceWire.decode r).val=some fs) :
    (execute (validMachine F d) w r).val=[(OneCallDecision.decideReply (decode w).val.1
      (decode w).val.2 (RepeatedConstruction.prepare F d (decode w).val.1).val.2 (some fs)).val] := by
  obtain ⟨bs,readDict,correctDict⟩:=dictionary_ok F d w hw
  rw [validMachine,ForestWalkCore.fed,CompilePair.join_ok,Wire.correct,val_apply,
    packed F d w r ok readDict,Checker.check.run,Checker.correct,correctDict,decodedFaces,decodedEdges]
  rfl

private def searchOp : Op Checker.Input (List N) := fst.comp Checker.selection

def recover (F : Constants) (d : ℕ) : Machine :=
  ForestWalkCore.feed CompilePair.join ((inputFields F d).apply searchOp.tm).machine

theorem witness_word (F : Constants) (d : ℕ) (w r : Word) (hw : Legal w) {fs}
    (ok : (FaceWire.decode r).val=some fs) :
    (execute (recover F d) w r).val=Words.encode
       (OraclePrograms.resume (decode w).val.1 (RepeatedConstruction.prepare F d (decode w).val.1).val.2 fs).val := by
  obtain ⟨bs,eq,h⟩:=dictionary_ok F d w hw
  rw [recover,ForestWalkCore.fed,CompilePair.join_ok,Wire.correct,val_apply,
    packed F d w r ok eq,searchOp.run]
  let ys:=Checker.selection.val ((fs.map Groups.fbin,(decode w).val.1.map Groups.ebin),bs)
  change enc ys=_
  have out : ys.map N.n=_ := Checker.selected _ _ _
  rw [decodedFaces,decodedEdges,h] at out
  rw [←out,←Parse.binary_list]
  have same : (ys.map N.n).map N.mk=ys := by simp [List.map_map,Function.comp_def]
  rw [same]

def verifier (F : Constants) (d : ℕ) := GuardNative.machine (validMachine F d)

theorem exact_word (F : Constants) (d : ℕ) (w r : Word) (hw : Legal w) :
    (execute (verifier F d) w r).val=[(OneCallDecision.decideReply (decode w).val.1
      (decode w).val.2 (RepeatedConstruction.prepare F d (decode w).val.1).val.2 (FaceWire.decode r).val).val] := by
  cases e:(FaceWire.decode r).val with
  | none=>exact GuardNative.rejected _ _ _ e
  | some fs=>exact (GuardNative.forwarded _ _ _ e).trans (parsed F d w r hw e)

theorem reply_code (F : Constants) (d : ℕ) : OracleAssembly.ReplyCode F d (verifier F d) := by
  intro w hw r
  rw [exact_word F d w r hw];rfl

end MostLikelyDelaunay.ReplyMachine
