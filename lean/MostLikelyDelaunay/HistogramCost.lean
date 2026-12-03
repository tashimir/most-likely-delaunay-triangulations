-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.EmpiricalSelection
import Mathlib.Tactic

namespace MostLikelyDelaunay.HistogramCost

variable {T : Type*} [DecidableEq T]

def tally (a : Option T) : List (Option T) → ℕ × ℕ
  | []=>(0,0)
  | x::xs=>
    let r:=tally a xs
    (r.1+(if x=a then 1 else 0),r.2+1)

theorem tally_exact (a : Option T) (xs : List (Option T)) :
    tally a xs=(xs.count a,xs.length) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    by_cases eq:x=a <;> simp [tally,ih,eq]

def scan (xs : List (Option T)) (current : T) : List T → T × ℕ
  | []=>(current,0)
  | t::ts=>
    let c:=tally (some current) xs
    let d:=tally (some t) xs
    let r:=scan xs (if c.1<d.1 then t else current) ts
    (r.1,c.2+d.2+1+r.2)

theorem scan_exact (xs : List (Option T)) (current : T) (ts : List T) :
    scan xs current ts=(EmpiricalSelection.choose (fun t=>xs.count (some t)) current ts,
      (2*xs.length+1)*ts.length) := by
  induction ts generalizing current with
  | nil=>simp [scan,EmpiricalSelection.choose]
  | cons t ts ih=>
    simp only [scan,tally_exact,ih,EmpiricalSelection.choose,List.length_cons,Prod.mk.injEq,true_and]
    ring

theorem sparse {T : Type*} [DecidableEq T] (xs : List (Option T)) (fallback : T) :
    let r:=scan xs fallback (xs.filterMap id)
    r.1=EmpiricalSelection.validMode xs fallback ∧ r.2≤(2*xs.length+1)*xs.length := by
  dsimp only
  rw [scan_exact]
  exact ⟨rfl,Nat.mul_le_mul_left _ (List.length_filterMap_le id xs)⟩

end MostLikelyDelaunay.HistogramCost
