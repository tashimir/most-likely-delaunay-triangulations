-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BuildCircuit
import MostLikelyDelaunay.ForestFromEdges

namespace MostLikelyDelaunay.RootRange
open WordMachine CompileUnary CompilePair CompileLists Fold
open PrecisionWords BuildCircuit
open ForestFromEdges (vertex)
open ForestWalkCore (pair_size)
open FaceCost (powP powP_at P)

private def trace (i : ℕ) := pairWord (tally i) (pack tally (List.range i))
private def stepM := mk (cat (EmptyMachine.fixed [true]) (side true))
    (cat (side false) (recWord (side true)))
private def width := powP (.plus .var (.k 1)) 2
def machine := thenDo (call (EmptyMachine.fixed (trace 0)) input.machine (Iterate.machine stepM width)) (side false)

private theorem next (i : ℕ) : (execute stepM (trace i) []).val=trace (i+1) := by
  rw [stepM,mk_ok,cat_ok,cat_ok,rec_ok,EmptyMachine.fixed_ok]
  simp only [trace,halves,ite_true,Bool.false_eq_true,ite_false,List.range_succ,pack_append]
  simp [tally,List.replicate_succ,pack]

private theorem trace_size (i : ℕ) : (trace i).length=(i+1)^2 := by
  have h (j : ℕ) : (pack tally (List.range j)).length=j^2 := by
    induction j with
    | zero=>rfl
    | succ j ih=>
      rw [List.range_succ,pack_append,List.length_append,ih]
      change j^2+(pairWord (tally j) []).length=(j+1)^2
      simp only [pair_size,tally,List.length_replicate,List.length_nil,Nat.add_zero]
      ring
  rw [trace,pair_size,h]
  simp only [tally,List.length_replicate]
  ring

theorem exact_range (n : ℕ) : (execute machine (tally n) []).val=pack vertex (List.finRange n) := by
  have stage:=(Iterate.trace stepM width (trace 0) (tally n) trace rfl
    (fun i _=>next i) (fun i hi=>by
      rw [trace_size]
      simp only [width,powP_at,P.atN,trace_size,tally,List.length_replicate] at *
      exact Nat.pow_le_pow_left (by omega) _))
  have fins : (List.finRange n).map Fin.val=List.range n :=by
    apply List.ext_getElem <;> simp
  rw [machine,thenDo,Compose.exact_result,invoke,input.correct,val_input,EmptyMachine.fixed_ok,stage]
  rw [show (tally n).length=n from List.length_replicate]
  rw [trace,halves,←fins]
  change pack tally ((List.finRange n).map Fin.val)=pack vertex (List.finRange n)
  unfold pack
  rw [List.flatMap_map]
  rfl

end MostLikelyDelaunay.RootRange
