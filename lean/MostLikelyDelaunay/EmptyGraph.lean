-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.OracleAssembly
import MostLikelyDelaunay.EmptyMachine
import MostLikelyDelaunay.EmptyPred

namespace MostLikelyDelaunay.EmptyGraph
open MachineModel ClassesEncoding WordMachine GraphWrapper
open OracleAssembly WordKernel ClassesNative

def prepare :=EmptyMachine.fixed (QueryWriter.coordList Preprocessing.emptyPacket.1)

def check :=Compose.machine (GraphScan.machine EmptyPred.pass)
  (EmptyMachine.flip EmptyMachine.boolReply)

theorem coordinates (i : GraphCode) (w : Word) (empty : (decode w).val.1=[]) :
    (execute prepare w []).val=QueryWriter.coordList (packet i w).1 := by
  rw [prepare,EmptyMachine.fixed_ok]
  simp only [packet,empty,RepeatedConstruction.prepare,ite_true]

theorem empty_check (k : ℕ) : (Verify.check [] k []).val=decide (k=0) := by
  have H:=Verify.check_iff [] k []
  simp only [List.toFinset_nil,Finset.card_empty,Nat.le_zero] at H
  have valid : Original.independent [] ∅ := by simp [Original.independent]
  rw [and_iff_right valid] at H
  cases h:(Verify.check [] k []).val <;> simp_all

theorem reply (i : GraphCode) (w v : Word) (empty : (decode w).val.1=[]) :
    (execute check w v).val.headD false=checked i w v := by
  rw [check,Compose.exact_result,EmptyPred.native_test,EmptyMachine.flip_run,
    EmptyMachine.boolReply_ok]
  have condition : (decode w).val=([],0) ↔ (decode w).val.2=0 := by
    rw [Prod.ext_iff];simp [empty]
  simp only [condition,List.headD_cons,checked,packet,empty,RepeatedConstruction.prepare,ite_true]
  cases h:(FaceWire.decode v).val with
  | none=>simp [OneCallDecision.decideReply]
  | some faces=>
    change (decide ((decode w).val.2=0) && true)=(Verify.check [] (decode w).val.2 []).val
    rw [Bool.and_true,empty_check]

theorem same_trials (f : MapCode) (i : GraphCode)
    (empty : ∀ x,(decode (source f x)).val.1=[]) :
    ∃ q : WordCode,SameTrials (FiniteReader.graphTrial f i) (wordKernel q) := by
  apply ImplementationBoundary.compile_map f i (wrapper i prepare check)
  intro x r _
  rw [wrapper_exact i prepare check _ _ (coordinates i _ (empty x)) (fun v=>reply i _ v (empty x))]

end MostLikelyDelaunay.EmptyGraph
