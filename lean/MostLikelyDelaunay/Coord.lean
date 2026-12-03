-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Digits
import MostLikelyDelaunay.PackedAdd
import MostLikelyDelaunay.GridRealizerBits

namespace MostLikelyDelaunay.Coord
open WordMachine BuildCircuit Digits CompilePair
open CompileUnary (tally)
open Fold (call invoke)

private def twice (a : Wire) := WireCat a a
private theorem doubled (a : Wire) (w : Word) (n : ℕ) (h : a.val w=tally n) :
    (twice a).val w=tally (2*n) := by
  change a.val w++a.val w=_
  rw [h,tally,←List.replicate_add,two_mul]
  rfl

def inputWord (n i j : ℕ) := pairWord (tally n) (pairWord (tally i) (tally j))
private def A := (twice input.L).pair (twice input.R.R)
private def B := twice input.R.L
def machine := call (A.apply segmentM).machine (B.apply pow2).machine PackedAdd.machine

private theorem four (n : ℕ) : (2:ℕ)^(2*n)=4^n := by rw [pow_mul];rfl

theorem geometric (n i j : ℕ) (hj : j≤n) :
    (execute machine (inputWord n i j) []).val=(4^n+4^i-4^j).bits := by
  let w:=inputWord n i j
  have a : A.val w=pairWord (tally (2*n)) (tally (2*j)) := by
    rw [A,val_pair,doubled input.L w n (by simp [w,inputWord,Wire.L,val_side,val_input,proj]),
      doubled input.R.R w j (by simp [w,inputWord,Wire.R,val_side,val_input,proj])]
  have b : B.val w=tally (2*i) := doubled _ _ _ (by simp [w,inputWord,Wire.L,Wire.R,val_side,val_input,proj])
  change (execute machine w []).val=_
  rw [machine,invoke,Wire.correct,Wire.correct,val_apply,val_apply,a,b,segment_ok _ _ (by omega),
    pow2_ok,PackedAdd.add_ok,four,four,four]
  have h:4^j≤(4:ℕ)^n:=Nat.pow_le_pow_right (by decide) hj
  apply congrArg Nat.bits
  exact (Nat.sub_add_comm h).symm

theorem coordinate (n i j : ℕ) (hi : i≤n) (hj : j≤n) :
    (execute machine (inputWord n i j) []).val=(GridRealizer.coordinate n i j).val.bits := by
  rw [geometric n i j hj,GridRealizer.coordinate_value hi hj]

end MostLikelyDelaunay.Coord
