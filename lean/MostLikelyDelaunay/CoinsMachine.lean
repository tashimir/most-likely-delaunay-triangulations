-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.WordMachine

namespace MostLikelyDelaunay.CoinsMachine
open WordMachine BitArithmeticWords

private def copyRow (a b : Bool) : Rule 0 :=
  ⟨0,some a,some b,none,0,⟨some a,.right⟩,⟨some b,.right⟩,⟨none,.stay⟩,some b⟩

abbrev machine : Machine :=
  ⟨0,[copyRow false false,copyRow false true,copyRow true false,copyRow true true],1⟩

private def suffixTape (leftRev : List Cell) : Word → Tape
  | [] => ⟨leftRev,none,[]⟩
  | x::xs => ⟨leftRev,some x,xs.map some⟩

private def state (xleft rleft : List Cell) (xs rs out : Word) : Config 0 :=
  ⟨0,suffixTape xleft xs,suffixTape rleft rs,Tape.load [],out⟩

private theorem matched (xleft rleft : List Cell) (xs rs out : Word) (x r : Bool) :
    machine.rules.find? (state xleft rleft (x::xs) (r::rs) out).matches=some (copyRow x r) := by
  cases x <;> cases r <;> rfl

private theorem next_state (xleft rleft : List Cell) (xs rs out : Word) (x r : Bool) :
    (state xleft rleft (x::xs) (r::rs) out).next (copyRow x r)=
      state (some x::xleft) (some r::rleft) xs rs (r::out) := by
  cases xs <;> cases rs <;> rfl

private theorem missing_x (xl rl : List Cell) (rs out : Word) :
    machine.rules.find? (state xl rl [] rs out).matches=none := by cases rs <;> rfl

private theorem missing_r (xl rl : List Cell) (x : Bool) (xs out : Word) :
    machine.rules.find? (state xl rl (x::xs) [] out).matches=none := by cases x <;> rfl

private theorem copied (xs rs out : Word) (xl rl : List Cell) (fuel : List Unit)
    (enough : xs.length≤fuel.length) :
    (simulate machine fuel (state xl rl xs rs out)).val=(rs.take xs.length).reverse++out := by
  induction xs generalizing rs out xl rl fuel with
  | nil =>
    cases fuel with
    | nil=>rfl
    | cons a fuel=>simp only [simulate];rfl
  | cons x xs ih =>
    cases fuel with
    | nil=>simp at enough
    | cons a fuel=>
      have h : xs.length≤fuel.length := by simpa only [List.length_cons,Nat.add_le_add_iff_right] using enough
      cases rs with
      | nil=>simp only [simulate,missing_r xl rl x xs out];rfl
      | cons r rs=>
        simp only [simulate,matched xl rl xs rs out x r,next_state xl rl xs rs out x r]
        rw [ih rs (r::out) (some x::xl) (some r::rl) fuel h]
        simp

theorem execute_take (ruler seed : Word) :
    (execute machine ruler seed).val=seed.take ruler.length := by
  let ticks:=(clock (base ruler seed) machine.exponent).val
  have len : ticks.length=ruler.length+seed.length+2 := by simp [ticks,clock_length,base]
  have e:=copied ruler seed [] [] [] ticks (by omega)
  have id : start machine ruler seed=state [] [] ruler seed [] := by cases ruler <;> cases seed <;> rfl
  change (simulate machine ticks (start machine ruler seed)).val.reverse=_
  rw [id,e]
  simp

theorem linear_cost (ruler seed : Word) :
    (execute machine ruler seed).cost≤10000*(ruler.length+seed.length+2) := by
  let b:=base ruler seed
  let t:=(clock b machine.exponent).val
  let s:=start machine ruler seed
  have l : t.length=ruler.length+seed.length+2 := by simp [t,b,clock_length,base]
  have ct : (clock b machine.exponent).cost=6*(ruler.length+seed.length+2)+4 := by
    change (clock b 1).cost=_
    simp [clock,copies_spec,b,base,Nat.mul_comm]
    omega
  have ⟨a,z⟩:=simulate_bound machine t s
  change (simulate machine t s).val.length≤0+t.length at a
  change (simulate machine t s).cost≤(t.length+1)*(640+1) at z
  change 12*(ruler.length+seed.length+2)+(clock b machine.exponent).cost+(simulate machine t s).cost+
      2*(simulate machine t s).val.length+2≤_
  rw [ct];omega

end MostLikelyDelaunay.CoinsMachine
