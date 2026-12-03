-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PackedSize
import MostLikelyDelaunay.PackedAdd
import MostLikelyDelaunay.PackedMax

namespace MostLikelyDelaunay.PackedCombine
open WordMachine BuildCircuit PackedBase PackedSize
open GridEdgeListProducer GridComponentSeparation
open CompilePair (pairWord join join_ok)
open Fold (thenDo)
open EmptyMachine (fixed fixed_ok)

def shifted (k : ℕ) (p : ℕ×Coord) : ℕ×Coord := (p.1,shift k p.2)

private def shiftRow := input.R.L.pair ((on2 input.R.R.L input.L PackedAdd.machine).pair input.R.R.R)
theorem shifted_row (k : ℕ) (p : ℕ×Coord) :
    (execute shiftRow.machine (pairWord k.bits (row p)) []).val=row (shifted k p) := by
  rw [shiftRow.correct]
  simp only [shiftRow,shifted,row,coord,shift,Wire.L,Wire.R,val_side,val_input,val_pair,val2,proj,Bool.false_eq_true,
    ite_false,ite_true,PackedAdd.add_ok]

def shiftTable := MapEnv.machine shiftRow.machine
theorem shifted_table (k : ℕ) (c : Table) :
    (execute shiftTable (pairWord k.bits (table c)) []).val=table (c.map (shifted k)) :=
  MapEnv.exact_map Nat.bits row row shifted _ shifted_row k c

private def one : Wire := input.apply (fixed [true])
private def spanC := on2 (input.R.apply PackedMax.machine) one PackedAdd.machine
private def updateOffset := on2 input.L.L spanC PackedAdd.machine
private def shiftedRows := (input.L.L.pair input.R).apply shiftTable
private def updateTable := (input.L.R.pair shiftedRows).apply (GraphScan.machine (CompileLists.unpackPass true))
private def action := updateOffset.pair updateTable
private def step := MapEnv.feed join action.machine
theorem updated (s : ℕ×Table) (c : Table) :
    (execute step (acc s) (table c)).val=acc (next s c) := by
  rcases s with ⟨k,cs⟩
  let w:=pairWord (acc (k,cs)) (table c)
  have span_ok : spanC.val w=(span c).bits := by
    simp only [spanC,w,val2,val_apply,one,Wire.R,val_side,val_input,proj,Bool.false_eq_true,ite_false,
      PackedMax.exact_max,fixed_ok]
    exact PackedAdd.add_ok (mx c) 1
  have off : updateOffset.val w=(k+span c).bits := by
    rw [updateOffset,val2,span_ok]
    simp only [w,acc,Wire.L,val_side,val_input,proj,ite_true,PackedAdd.add_ok]
  have moved : shiftedRows.val w=table (c.map (shifted k)) := by
    simp only [shiftedRows,w,val_apply,val_pair,acc,Wire.L,Wire.R,val_side,val_input,proj,ite_true,
      Bool.false_eq_true,ite_false,shifted_table]
  have tab : updateTable.val w=table (cs++c.map (shifted k)) := by
    rw [updateTable,val_apply,val_pair,moved]
    simp only [w,acc,Wire.L,Wire.R,val_side,val_input,proj,ite_true,
      Bool.false_eq_true,ite_false,CompileLists.append_exact,table_append]
  rw [step,MapEnv.feed_ok,join_ok]
  change (execute action.machine w []).val=_
  rw [action.correct,action,val_pair,off,tab]
  rfl

private def runM := Fold.machine step width
def machine := thenDo (PrecisionWords.mk (fixed (acc (0,[]))) input.machine)
  (thenDo runM (Fold.side false))

theorem combined (cs : List Table) : (execute machine (bank cs) []).val=table (combine cs 0) := by
  have h:=Fold.exact_fold acc table next step width updated (0,[]) cs
    (fun pre rest e=>e ▸ room pre rest)
  rw [machine,thenDo,Compose.exact_result,Compose.exact_result,PrecisionWords.mk_ok,
    fixed_ok,input.correct,val_input]
  change (execute _ (execute (Fold.machine step width) (Fold.state acc table (0,[]) cs) []).val []).val=_
  rw [h,accumulated,List.nil_append]
  exact Fold.halves false _ _

end MostLikelyDelaunay.PackedCombine
