-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRemovalCoordinateBits
import MostLikelyDelaunay.GridRecoveredPeelBits

namespace MostLikelyDelaunay.GridMeasuredComponentBits
open FaceCost FaceCost.Code BitArithmeticWords GridInsertion GridContourPeeling GridEdgeListProducer
  GridCollarScanBits GridCollarTableBits GridCollarConstructionBits GridCollarOperandBits
  GridForest PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingProducer
  BitGridInputEmbedding GridDiskPeel

def component (n : ℕ) (rs : Rotation) : Meter (Option (List (ℕ×Coord))) :=
  let w:=capSize n
  let ds:=arcRows rs
  let pre:=(4*(rs.length+ds.length)+4)*slot w
  match ds.head? with
  | none => ⟨none,pre⟩
  | some seed =>
    let initial:=GridCollarTableBits.init n w rs seed
    let order:=GridRecoveredPeelBits.steps n rs seed initial.val.1 initial.val.2
    match order.val with
    | none => ⟨none,initial.cost+pre+order.cost+1⟩
    | some ss =>
      let xy:=GridRemovalCoordinateBits.run w n seed initial.val.1 ss
      ⟨some xy.val,initial.cost+pre+order.cost+xy.cost+1⟩

def bound : P :=
  let next : P:=.plus .var (.k 1)
  let labels : P:=.times (.k 8) (.plus (.times (.k 2) .var) (.k 1))
  .plus (.plus (.times (.k 16000000000) (powP next 4)) (.times (.k 100000000000000) (powP next 5)))
    (.plus (.comp GridRemovalCoordinateBits.readBudget labels) (.k 1))

theorem from_edges (es : Edges (Fin n)) (v : Fin n) (deg : ∀ u,(atVertex es u).length=3)
    (simplicity : (darts es).Nodup) (pl : Spherical es v) {rs : Rotation}
    (hr : GridEdgeListProducer.rotation es v=some rs) :
    (component n rs).val=GridEdgeListProducer.component n rs ∧
    (component n rs).cost≤bound.atN es.length := by
  obtain ⟨rr,ok,t,first,K,D⟩:=GridRecoveredInputDisk.input_disk es v deg simplicity pl
  obtain rfl : rr=rs := Option.some.inj (ok.symm.trans hr)
  obtain ⟨P,x,_,hp,outputs,_,_⟩:=GridRecoveredMap.recovered_map es v deg simplicity pl
  obtain rfl : rr=output x P := Option.some.inj (hr.symm.trans outputs)
  let rs:=output x P
  let c:=collar n rs t
  let w:=capSize n
  let pre:=(4*(rs.length+(arcRows rs).length)+4)*slot w
  let ini:=GridCollarTableBits.init n w rs t
  let order:=GridRecoveredPeelBits.steps n rs t c.1 c.2.2
  have limits:=physical_bounds deg hp x t
  have initial : ini.val=(c.1,c.2.2) := (init_spec n w w rs t limits.1 limits.2.1).1
  obtain ⟨out,peelOK,orderOK,orderCost⟩:=GridRecoveredPeelBits.from_edges es v deg simplicity pl outputs first
  obtain ⟨out',found,labels,_⟩:=D.peels
  obtain rfl : out'=out := Option.some.inj (found.symm.trans peelOK)
  obtain ⟨na,each⟩:=working_set deg simplicity hp x t
  let xy:=GridRemovalCoordinateBits.run w n t c.1 out'.steps
  have xyCost:=GridRemovalCoordinateBits.certified_time w n t out' ⟨na,fun a ha => (each a ha).1⟩ D.poles labels
  change (arcRows rs).head?=some t at first
  have startIn : (GridCollarTableBits.init n (capSize n) rs t).val=(c.1,c.2.2) := initial
  have ps : (GridRecoveredPeelBits.steps n rs t c.1 c.2.2).val=some out'.steps := orderOK
  have real : GridEdgeListProducer.component n rs=some (fromRemovals n t c.1 out'.steps) := by
    unfold GridEdgeListProducer.component
    rw [first]
    change (peel t.1 t.2 c.2.1 c.1.length c.1 [t.1,c.2.2,t.2]).bind _=_
    rw [peelOK];rfl
  constructor
  · change (component n rs).val=_
    rw [real]
    simp only [component,first,startIn,ps]
    exact congrArg some (GridRemovalCoordinateBits.exact_value ..)
  · have initialTime : ini.cost+pre≤16000000000*(es.length+1)^4 := by
      apply le_trans _ (edge_list_cost deg hp x t).1
      unfold material
      change _≤_+ini.cost+pre
      omega
    have h:=vertex_count es deg
    have wle : w≤8*(2*es.length+1) := by dsimp only [w,capSize];omega
    have emit:=xyCost.trans (GridRemovalCoordinateBits.readBudget.monotone wle)
    change (component n rs).cost≤_
    simp only [component,first,startIn,ps]
    change ini.cost+pre+order.cost+xy.cost+1≤_
    have oc : order.cost≤100000000000000*(es.length+1)^5 := orderCost
    unfold bound;simp only [FaceCost.P.atN,powP_at]
    exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add initialTime oc) emit) 1).trans_eq (by omega)

end MostLikelyDelaunay.GridMeasuredComponentBits
