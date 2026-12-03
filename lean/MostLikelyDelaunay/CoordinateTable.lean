-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RankRun
import MostLikelyDelaunay.RankProjection

namespace MostLikelyDelaunay.CoordinateTable
open GridInsertion WordMachine BuildCircuit LayoutRanks
open CompilePair (pairWord)
open CompileLists (pack)
open CompileUnary (tally)

def word (n : ℕ) (d : ℕ×ℕ) (active : List ℕ) (ps : List (Step ℕ)) :=
  pairWord (tally n) (pairWord (pairWord (tally d.1) (tally d.2)) (pairWord (pack tally active) (pack instr ps)))

private def activeW:=input.R.R.L
private def stepsW:=input.R.R.R
private def initW:=(input.R.L.pair activeW).apply start
private def bank:=(initW.pair stepsW).apply RankRun.machine
private def program:=((input.L.pair (activeW.apply (GraphScan.machine Fold.sizePass))).pair bank.R).apply RankProjection.machine
def machine:=program.machine

set_option linter.unusedSimpArgs false in
theorem from_removals (n : ℕ) (d : ℕ×ℕ) (active : List ℕ) (ps : List (Step ℕ))
    (h : ∀ p∈ps,p.left∈active ∧ p.right∈active) (cap : 2+ps.length≤active.length) :
    (execute machine (word n d active ps) []).val=
      PackedBase.table (GridEdgeListProducer.fromRemovals n d active ps) := by
  let s:=(State.init d.1 d.2).build ps
  have sm:=GridNamedCoordinateBits.finalSmall (State.init d.1 d.2) ps (GridNamedCoordinateBits.startSmall d.1 d.2)
  have time:s.time=2+ps.length:=sm.2
  have bs:∀ v,s.birth v≤active.length:=fun v=>by have h:s.birth v<s.time:=(sm.1 v).2.2;omega
  have main:=RankRun.run active _ (GridNamedCoordinateBits.startSmall d.1 d.2) ps h
  simp only [Fold.state] at main
  let w:=word n d active ps
  have evA : activeW.val w=pack tally active := by
    simp only [activeW,w,word,Wire.L,Wire.R,val_side,val_input,proj,Bool.false_eq_true,ite_false,ite_true]
  have evP : stepsW.val w=pack instr ps := by
    simp only [stepsW,w,word,Wire.L,Wire.R,val_side,val_input,proj,Bool.false_eq_true,ite_false,ite_true]
  have evD : input.R.L.val w=pairWord (tally d.1) (tally d.2) := by
    simp only [w,word,Wire.L,Wire.R,val_side,val_input,proj,Bool.false_eq_true,ite_false,ite_true]
  have evN : input.L.val w=tally n := proj true _ _
  have init : initW.val w=tape active (State.init d.1 d.2) := by
    rw [initW,val_apply,val_pair,evD,evA,start_ok]
  have rows : bank.val w=tape active s := by
    rw [bank,val_apply,val_pair,init,evP,main]
  rw [RankSpec.value _ _ _ _ h cap]
  change (execute program.machine w []).val=_
  rw [program.correct,program,val_apply,val_pair,val_pair,evN,val_apply,evA,Fold.count]
  have bankPart : bank.R.val w=pack row (active.map (keyed s)) := by
    rw [Wire.R,val_side,rows]
    exact proj false _ _
  rw [bankPart]
  exact RankProjection.exact_rows n active.length active s bs

end MostLikelyDelaunay.CoordinateTable
