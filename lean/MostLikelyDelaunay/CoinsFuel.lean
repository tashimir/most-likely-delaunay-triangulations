-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CoinsFuelScan
import MostLikelyDelaunay.CoinsFuelPower
import MostLikelyDelaunay.PolynomialBounds

namespace MostLikelyDelaunay.CoinsFuel
open WordMachine StackTape Registers FaceCost PolynomialBounds

private def multP (b p : P) : P :=
  .plus (.plus (.times p (.plus (.times (.k 2) b) (.k 3))) (.times p b)) (.k 3)

private def workP (b p : P) : ℕ→P
  | 0=>.plus (.k 1) b
  | d+1=>.plus (multP b p) (workP b (.times p b) d)

private theorem workP_eval (b p : P) (d n : ℕ) :
    (workP b p d).atN n=powerTime (b.atN n) (p.atN n) d := by
  induction d generalizing p with
  | zero=>rfl
  | succ d ih=>change (multP b p).atN n+_=_
               rw [ih];rfl

def spent (d n : ℕ) := d+((2*n+6)+powerTime (n+2) 1 d)

def spentP (d : ℕ) : P := .plus (.k d) (.plus (.plus (.times (.k 2) .var) (.k 6))
  (workP (.plus .var (.k 2)) (.k 1) d))

theorem spentP_eval (d n : ℕ) : (spentP d).atN n=spent d n := by
  simp only [spentP,P.atN,workP_eval,spent]

theorem spent_poly (d : ℕ) : ∃ C j : ℕ,∀ n,spent d n≤C*(n+1)^j := by
  obtain ⟨C,j,h⟩:=(spentP d).power
  exact ⟨C,j,fun n=>(spentP_eval d n) ▸ h n⟩

theorem generate (d : ℕ) (x r out : Word) :
    let z:=image (label d 11) (bank x r [] 0 0 0 ((x.length+r.length+2)^d)) out
    Steps (code d) (spent d (x.length+r.length)) (image 0 (bank x r [] 0 0 0 0) out) z ∧
      action (code d) z=none := by
  have a:=initialized d x r out
  have b:=measure x r d
  have c:=power x r (x.length+r.length+2) 1 d
  rw [Nat.one_mul] at c
  exact ⟨append_steps a (real_path d out (b.then_run c)),by rw [core_action];rfl⟩

theorem register12 (d : ℕ) (x r : Word) :
    array (bank x r [] 0 0 0 ((x.length+r.length+2)^d)) [] 12=
      unary ((WordMachine.clock (WordMachine.base x r) d).val.length) := by
  rw [clock_length]
  simp only [WordMachine.base,List.length_replicate]
  rfl

end MostLikelyDelaunay.CoinsFuel
