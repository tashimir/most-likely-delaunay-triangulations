-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.EliminationBackStep
import MostLikelyDelaunay.EliminationDescent

namespace MostLikelyDelaunay.EliminationBack
open WordMachine TMRegisterScan PlaneEmbeddingXor
open EliminationBackStep (state)
open EliminationDescent (pivots)
open EliminationRows (vars wire)

def stepWord (w : Word) := (execute EliminationBackStep.machine w []).val

theorem complete (n : ℕ) (rs : List (Row n)) (history : List Word) :
    stepWord^[n] (state [] (pivots n rs history))=state (vars n (solve n rs).val) history := by
  induction n generalizing history with
  | zero=>rfl
  | succ n ih=>
    let p:=pivot n rs
    let rem:=rs.map (clear n p)
    change stepWord^[n+1] (state [] (pivots n rem (wire n p::history)))=_
    rw [Function.iterate_succ_apply',ih rem (wire n p::history)]
    exact EliminationBackStep.step n p (solve n rem).val history

theorem history_size (n : ℕ) (rs : List (Row n)) (h : List Word) :
    (bank (pivots n rs h)).length=n*(n+2)+(bank h).length := by
  induction n generalizing h with
  | zero=>simp [pivots]
  | succ n ih=>
    change (bank (pivots n (rs.map (clear n (pivot n rs))) (wire n (pivot n rs)::h))).length=_
    rw [ih]
    change n*(n+2)+(record (wire n (pivot n rs))++bank h).length=_
    rw [List.length_append,Bootstrap.record_size,EliminationRows.wire_length]
    ring

theorem start_size (n : ℕ) (rs : List (Row n)) (h : List Word) :
    (state [] (pivots n rs h)).length=(n+1)^2+(bank h).length := by
  rw [EliminationBackStep.state_length,history_size];simp;ring

theorem intermediate (n : ℕ) (rs : List (Row n)) (h : List Word) (j : ℕ) (hj : j≤n) :
    (stepWord^[j] (state [] (pivots n rs h))).length≤(state [] (pivots n rs h)).length := by
  induction n generalizing j h with
  | zero=>have eq : j=0 := by omega
          subst j;exact le_rfl
  | succ n ih=>
    by_cases short : j≤n
    · exact ih _ _ j short
    · have last : j=n+1 := by omega
      subst j
      rw [complete,start_size,EliminationBackStep.state_length,EliminationRows.vars_length]
      nlinarith only [Nat.zero_le n,Nat.zero_le (n^2)]

theorem wire_solution (n : ℕ) (rs : List (Row n)) :
    wire n (solve n rs).val=vars n (solve n rs).val++[false] := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    let p:=pivot n rs
    let x:=(solve n (rs.map (clear n p))).val
    change eval n p x::wire n x=(eval n p x::vars n x)++[false]
    exact congrArg (eval n p x::·) (ih (rs.map (clear n p)))

end MostLikelyDelaunay.EliminationBack
