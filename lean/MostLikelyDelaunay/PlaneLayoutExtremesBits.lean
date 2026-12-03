-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.PlaneLayoutTables

namespace MostLikelyDelaunay.PlaneLayoutExtremesBits

open FaceCost BitArithmeticWords

def scan (small : Bool) : List ℚ → Meter (Option ℚ)
  | [] => ⟨none,1⟩
  | x::xs =>
    let b := scan small xs
    match b.val with
    | none => ⟨some x,b.cost+width x+3⟩
    | some y =>
      let compare := BitArithmeticFace.compareBits .le x y
      ⟨some (if compare.val then (if small then x else y) else (if small then y else x)),
        b.cost+compare.cost+width x+width y+3⟩

theorem scan_exact (small : Bool) (xs : List ℚ) :
    (scan small xs).val=if small then xs.min? else xs.max? := by
  induction xs with
  | nil => cases small <;> rfl
  | cons x xs ih =>
    cases small <;> simp only [scan,ih,List.min?_cons,List.max?_cons,↓reduceIte]
    · cases h : xs.max? with
      | none => rfl
      | some y =>
        change some (if (BitArithmeticFace.compareBits .le x y).val then y else x) = some (max x y)
        rw [(BitArithmeticFace.comparison_implements .le x y).1]
        change some (if decide (x≤y) then y else x) = some (max x y)
        by_cases hxy : x≤y <;> simp [hxy,max_def]
    · cases h : xs.min? with
      | none => rfl
      | some y =>
        change some (if (BitArithmeticFace.compareBits .le x y).val then x else y) = some (min x y)
        rw [(BitArithmeticFace.comparison_implements .le x y).1]
        change some (if decide (x≤y) then x else y) = some (min x y)
        by_cases hxy : x≤y <;> simp [hxy,min_def]

theorem scan_cost (small : Bool) (N : ℕ) (xs : List ℚ) (h : width xs≤N) :
    (scan small xs).cost≤(xs.length+1)*(arithP.atN (N+1)+N+5) := by
  induction xs with
  | nil => change 1≤(0+1)*_; simp
  | cons x xs ih =>
    change width x+1+width xs≤N at h
    have t := ih (show width xs≤N by omega)
    change (scan small (x::xs)).cost≤(xs.length+1+1)*_
    rw [Nat.add_mul,Nat.one_mul]
    cases hit : (scan small xs).val with
    | none => simp only [scan,hit]; omega
    | some y =>
      have found := hit
      rw [scan_exact] at found
      have mem : y∈xs := by
        cases small
        · exact List.max?_mem found
        · exact List.min?_mem found
      have wy := width_le_of_mem mem
      have w : width (x,y)≤N+1 := by change width x+width y+1≤_; omega
      have c := (BitArithmeticFace.comparison_implements .le x y).2
      change _ ≤ arithP.atN (width (x,y)) at c
      have cost := c.trans (arithP.monotone w)
      simp only [scan,hit]; omega

theorem extremes_binary (small : Bool) (xs : List ℚ) :
    (scan small xs).val.getD 0=(PlaneLayoutTables.extremes small).val xs ∧
    (scan small xs).cost≤(PlaneLayoutTables.extremes small).cost xs := by
  refine ⟨?_,scan_cost small (width xs) xs le_rfl⟩
  rw [scan_exact]; cases small <;> rfl

end MostLikelyDelaunay.PlaneLayoutExtremesBits
