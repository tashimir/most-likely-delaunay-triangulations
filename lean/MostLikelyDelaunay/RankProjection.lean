-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RankSpec
import MostLikelyDelaunay.Coord
import MostLikelyDelaunay.PackedBase

namespace MostLikelyDelaunay.RankProjection
open WordMachine BuildCircuit LayoutRanks RankSpec GridInsertion
open CompileUnary (tally flag compareMachine compare_exact)
open CompilePair (pairWord)
open CompileLists (pack)
open CompileStructural (prod)
open PackedBase (on2 val2)

private def axes (idx : Wire) : Wire := (input.L.R.pair (idx.pair input.R.R.R.R)).apply Coord.machine
private def testRow : Wire :=
  let v:=input.R.L
  let xy:=(axes input.R.R.L).pair (axes input.R.R.R.L)
  (on2 input.L.L v compareMachine).test (K (flag true)) (K []) ((v.pair xy).pair (K []))

set_option linter.unusedSimpArgs false in
private theorem one (n N : ℕ) (s : State ℕ) (v : ℕ) (h : s.birth v≤N) :
    (execute testRow.machine (pairWord ((prod tally tally) (n,N)) (row (keyed s v))) []).val=
      pack PackedBase.row ((kept n N s v).toList) := by
  rw [testRow.correct]
  simp only [testRow,val_test,val_pair,axes,val_apply,val2,K,Wire.L,Wire.R,val_side,val_input,proj,
    prod,row,tri,keyed,ranks,Bool.false_eq_true,ite_true,ite_false,compare_exact]
  have X:=Coord.geometric N (s.x v) (s.birth v) h
  have Y:=Coord.geometric N (s.y v) (s.birth v) h
  simp only [Coord.inputWord] at X Y
  rw [X,Y]
  by_cases le:n≤v
  · simp [le,kept,Nat.not_lt.mpr le,pack]
  · simp [le,kept,Nat.lt_of_not_ge le,flag,pack,PackedBase.row,PackedBase.coord,
      point,pairWord]

def machine := CutMap.machine testRow.machine
theorem exact_rows (n N : ℕ) (active : List ℕ) (s : State ℕ) (cap : ∀ v,s.birth v≤N) :
    (execute machine (pairWord ((prod tally tally) (n,N)) (pack row (active.map (keyed s)))) []).val=
      PackedBase.table (active.filterMap (kept n N s)) := by
  have eq : pack row (active.map (keyed s))=pack (fun v=>row (keyed s v)) active := by
    simp [pack,List.flatMap_map,Function.comp_def]
  rw [eq]
  exact CutMap.exact_filterMap (fun (_:Unit)=>(prod tally tally) (n,N)) (fun v=>row (keyed s v))
    PackedBase.row (fun _=>kept n N s) testRow.machine (fun _ v=>one n N s v (cap v)) () active

end MostLikelyDelaunay.RankProjection
