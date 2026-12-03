-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.EliminationBack
import MostLikelyDelaunay.Iterate

namespace MostLikelyDelaunay.EliminationBackNative
open WordMachine PlaneEmbeddingXor EliminationDescent EliminationRows
open EliminationBackStep (state)

def machine := Iterate.machine EliminationBackStep.machine .var

theorem exact_back (n : ℕ) (rs : List (Row n)) (history : List Word) :
    (execute machine (state [] (pivots n rs history)) (List.replicate n true)).val=
      state (vars n (solve n rs).val) history := by
  let x:=state [] (pivots n rs history)
  let r:=List.replicate n true
  have cap (j : ℕ) (hj : j≤r.length) :
      (EliminationBack.stepWord^[j] x).length≤x.length+r.length := by
    have h:=EliminationBack.intermediate n rs history j (by simpa [r] using hj)
    exact h.trans (Nat.le_add_right ..)
  have all:=Iterate.exact_iterate EliminationBackStep.machine .var x r cap
  change (execute machine x r).val=(EliminationBack.stepWord^[r.length] x) at all
  rw [show r.length=n from List.length_replicate] at all
  exact all.trans (EliminationBack.complete n rs history)

end MostLikelyDelaunay.EliminationBackNative
