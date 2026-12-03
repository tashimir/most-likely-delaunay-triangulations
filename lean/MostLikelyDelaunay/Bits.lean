-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.BinaryOps
import MostLikelyDelaunay.QuantileBits

namespace MostLikelyDelaunay.Bits
open WordMachine LayoutCode BinaryOps FairCoins
open GraphScan CompileLists
open CompilePair (join join_ok)
open Fold (thenDo side halves)
open PackedAdd (value)
open scoped BigOperators

private theorem unpack (w : List Bool) :
    scan (unpackPass false) 0 (enc w)=w := by
  induction w with
  | nil=>rfl
  | cons b w ih=>exact congrArg (b::·) ih

private def canonical := thenDo join (thenDo Numerals.machine (side true))

private theorem canonical_ok (w : Word) : (execute canonical w []).val=(value w).bits := by
  rw [canonical,thenDo,Compose.exact_result,Compose.exact_result,join_ok]
  change (execute (side true) (execute Numerals.machine (TMRegisterScan.bank [w]) []).val []).val=_
  rw [Numerals.canonical_fields,←GraphSearch.bank_bits]
  exact halves true _ _

def read : Op (List Bool) N where
  val w:=⟨value w⟩
  tm:=thenDo (GraphScan.machine (unpackPass false)) canonical
  run w:=by
    rw [thenDo,Compose.exact_result,execute_scan,unpack,canonical_ok]
    rfl

private theorem value_sum {k : ℕ} (w : Tape k) :
    value (List.ofFn w) = ∑ i : Fin k, (if w i then 1 else 0)*2^i.val := by
  induction k with
  | zero=>simp [value,List.ofFn_zero]
  | succ k ih=>
    rw [List.ofFn_succ]
    change Nat.bit (w 0) (value (List.ofFn (fun i=>w i.succ)))=_
    rw [ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,←Nat.mul_assoc,←Finset.sum_mul]
    cases w 0 <;> simp [Nat.bit] <;> omega

theorem read_exact {k : ℕ} (w : Tape k) :
    (read.val (List.ofFn w)).n=(QuantileBits.numeral k w).val := by
  change value (List.ofFn w)=(finFunctionFinEquiv (fun i=>finTwoEquiv.symm (w i))).val
  rw [finFunctionFinEquiv_apply,value_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases w i <;> rfl

end MostLikelyDelaunay.Bits
