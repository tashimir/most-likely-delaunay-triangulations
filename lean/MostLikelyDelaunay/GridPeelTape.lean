-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskNoCross

namespace MostLikelyDelaunay.GridPeelTape
open GridDiskPeel GridContourPeeling GridDiskFan GridInsertion GridDiskStars

variable {V : Type} [DecidableEq V]

def plan (a b : V) (R : V→List V) : ℕ→List V→List V→Option (List (Step V))
  | fuel,active,outer =>
    if outer=[a,b] then some [] else match fuel with
      | 0 => none
      | k+1 => do
        let (s,mid) ← scan (fun v => (R v).filter (fun w => decide (w∈active))) outer
        let tail ← plan a b R k (active.erase s.centre) ((cut s mid).new)
        return ⟨s.centre,s.left,s.right⟩::tail

theorem projects (a b : V) (R : V→List V) (fuel : ℕ) (active outer : List V)
    {out : Certified a b outer} (success : peel a b R fuel active outer=some out) :
    plan a b R fuel active outer=some out.steps.reverse := by
  induction fuel generalizing active outer with
  | zero =>
    unfold peel at success
    unfold plan
    split at success
    next ends =>
      split at success
      next _ => cases success; simp [ends]
      next _ => contradiction
    next bad => contradiction
  | succ k ih =>
    rw [peel] at success
    rw [plan]
    split at success
    next ends =>
      split at success
      next _ => cases success; simp [ends]
      next _ => contradiction
    next nonterminal =>
      rw [ite_eq_right nonterminal]
      let lookup:=scan (fun v => (R v).filter (fun w => decide (w∈active))) outer
      change (do let (s,mid) ← lookup; _)=some out at success
      change (do let (s,mid) ← lookup; _)=_
      cases eq : lookup with
      | none => rw [eq] at success; contradiction
      | some pair =>
        obtain ⟨s,mid⟩:=pair
        rw [eq] at success
        dsimp only [Bind.bind,Option.bind] at success ⊢
        split at success
        next outline =>
          split at success
          next peers =>
            let smaller:=(s.before++[s.left])++(mid++s.right::s.after)
            have form : (cut s mid).new=smaller := by simp [smaller,cut,Cut.new]
            cases got : peel a b R k (active.erase s.centre) smaller with
            | none => rw [got] at success; contradiction
            | some tail =>
              rw [got] at success
              dsimp only [Bind.bind,Option.bind] at success
              split at success
              next fresh =>
                subst outer
                cases success
                rw [form,ih _ _ got]
                simp
              next no => contradiction
          next no => contradiction
        next no => contradiction
end MostLikelyDelaunay.GridPeelTape
