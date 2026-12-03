-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PathScan
import MostLikelyDelaunay.EliminationRows
import MostLikelyDelaunay.Iterate
import MostLikelyDelaunay.PlaneEmbeddingTree

namespace MostLikelyDelaunay.RotationBit
open WordMachine Fold CompileUnary CompilePair PlaneEmbeddingTree PlaneEmbeddingXor
open GraphScan (machine)
open PathScan (shift peek tail_ok head_ok)
open EliminationRows (wire)

private def rest := Iterate.machine (GraphScan.machine shift) .var
def machine := thenDo (call (side true) (side false) rest) (GraphScan.machine peek)

private theorem rest_ok (w : Word) (i : ℕ) : (execute rest w (tally i)).val=w.drop i := by
  have h:=Iterate.trace (GraphScan.machine shift) .var w (tally i)
    (fun j=>w.drop j) rfl (fun j _=>by rw [tail_ok,List.tail_drop]) (fun j _=>by
      simp only [List.length_drop,FaceCost.P.atN]
      omega)
  simpa only [rest,tally,List.length_replicate] using h

theorem at_index (w : Word) (i : ℕ) :
    (execute machine (pairWord w (tally i)) []).val=[(w.drop i).headD false] := by
  simp only [machine,thenDo,Compose.exact_result,invoke,halves,ite_true,Bool.false_eq_true,ite_false,rest_ok,head_ok]

theorem read_wire (n : ℕ) (x : Row n) (v : Fin n) :
    ((wire n x).drop v.val).headD false=readBit _ x v := by
  induction n with
  | zero=>exact v.elim0
  | succ n ih=>
    refine Fin.cases ?_ (fun i=>?_) v
    · rfl
    · exact ih _ _

end MostLikelyDelaunay.RotationBit
