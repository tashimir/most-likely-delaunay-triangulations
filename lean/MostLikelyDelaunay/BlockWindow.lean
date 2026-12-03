-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.CellCandidates
import MostLikelyDelaunay.CoinSampling

namespace MostLikelyDelaunay.BlockWindow
open LayoutCode LayoutIndex LayoutFrameTools FairCoins

def window : Op ((ℕ×ℕ)×List Bool) (List Bool) :=
  (fst.L.pair ((fst.comp CellCandidates.mulU).pair snd |>.comp drop)).comp takeOp

theorem window_val (width index : ℕ) (xs : List Bool) :
    window.val ((width,index),xs)=(xs.drop (width*index)).take width :=
  take_value _ _

private def one : Op ((ℕ×List Bool)×ℕ) (List Bool) :=
  ((fst.L.pair snd).pair fst.R).comp window

def chunks : Op ((ℕ×ℕ)×List Bool) (List (List Bool)) :=
  ((fst.R.pair snd).pair (fst.L.comp range)).comp one.mapE

theorem chunks_val (n k : ℕ) (xs : List Bool) :
    chunks.val ((n,k),xs)=(List.range n).map (fun i=>(xs.drop (k*i)).take k) := by
  change (List.range n).map (fun i=>window.val ((k,i),xs))=_
  simp only [window_val]

theorem window_exact {n k : ℕ} (w : Tape (n*k)) (i : Fin n) :
    window.val ((k,i.val),List.ofFn w)=List.ofFn (CoinSampling.blocks n k w i) := by
  rw [window_val]
  have space : k*i.val+k≤n*k := by
    rw [Nat.mul_comm k i.val,←Nat.succ_mul];exact Nat.mul_le_mul_right _ i.isLt
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]
    exact Nat.min_eq_left (by omega)
  · intro j h1 h2
    simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
    apply congrArg w
    apply Fin.ext
    change k*i.val+j=j+k*i.val
    omega

theorem chunks_exact {n k : ℕ} (w : Tape (n*k)) :
    chunks.val ((n,k),List.ofFn w)=List.ofFn (fun i=>List.ofFn (CoinSampling.blocks n k w i)) := by
  rw [chunks_val]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have h : j<n := by simpa using h2
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact (window_val k j (List.ofFn w)).symm.trans (window_exact w ⟨j,h⟩)

end MostLikelyDelaunay.BlockWindow
