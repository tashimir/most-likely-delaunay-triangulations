-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.FaceCostRay
import MostLikelyDelaunay.BitArithmeticFace

namespace MostLikelyDelaunay.FaceCost

open RationalClearance RationalClearanceBits BitArithmeticWords

def maxWord (w a b : ℕ) : Meter ℕ :=
  let cmp := ripple true w a b 1
  ⟨if cmp.val.2=1 then a else b,cmp.cost+2*w+2⟩

theorem maxWord_exact {w a b : ℕ} (ha : a<2^w) (hb : b<2^w) : (maxWord w a b).val = max a b := by
  unfold maxWord; simp only [(compare_sub w a b ha hb).1]
  by_cases h : b≤a
  · simp [h]
  · simp [h,max_eq_right (le_of_not_ge h)]

theorem maxWord_cost (w a b : ℕ) : (maxWord w a b).cost = 26*w+4 := by
  simp [maxWord,ripple_cost]; omega

def heightScan (w : ℕ) : List ℚ → Meter ℕ
  | [] => ⟨1,1⟩
  | x::xs =>
    let tail := heightScan w xs
    let h := maxWord w x.num.natAbs x.den
    let m := maxWord w h.val tail.val
    ⟨m.val,tail.cost+h.cost+m.cost+2⟩

theorem heightScan_exact (xs : List ℚ) (B : ℕ) (xsBound : ∀ x∈xs, bounded x B) :
    (heightScan (B+1) xs).val = maxHeight xs := by
  have grow : 2^B < (2:ℕ)^(B+1) := by
    rw [pow_succ]
    have : 0<(2:ℕ)^B := by positivity
    omega
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht : ∀ a∈xs, bounded a B := fun a ha => xsBound a (by simp [ha])
    have h := xsBound x (by simp)
    obtain ⟨n,d⟩ := max_le_iff.mp h
    change (maxWord _ (maxWord _ _ _).val (heightScan _ xs).val).val = _
    rw [maxWord_exact (n.trans_lt grow) (d.trans_lt grow),ih ht]
    exact maxWord_exact (h.trans_lt grow) ((maxHeightBound xs B ht).trans_lt grow)

theorem heightScan_cost (w : ℕ) (xs : List ℚ) : (heightScan w xs).cost = xs.length*(52*w+10)+1 := by
  induction xs with
  | nil => simp [heightScan]
  | cons x xs ih =>
    simp only [heightScan,ih,maxWord_cost,List.length_cons,Nat.add_mul,one_mul]; omega

theorem padding (n : ℕ) : 100*(n+2) ≤ arithP.atN n := by
  rw [arithP_at]
  have h : n+2 ≤ (n+2)^4 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0<n+2) (by decide : 1≤4))
  omega

theorem maxHeight_implements (xs : List ℚ) :
    ((heightScan (width xs+1) xs).val : ℚ) = maxHeightC.val xs ∧
    (heightScan (width xs+1) xs).cost ≤ maxHeightC.cost xs := by
  constructor
  · change ((heightScan (width xs+1) xs).val : ℚ) = ((maxHeight xs:ℕ):ℚ)
    exact_mod_cast heightScan_exact xs (width xs) (fun q h => (ratBound q).trans
      (Nat.pow_le_pow_right (by decide) (width_le_of_mem h)))
  · rw [heightScan_cost]
    change _ ≤ 4*(xs.length+1)*arithP.atN (width xs)
    have h := padding (width xs)
    have per : 52*(width xs+1)+10 ≤ arithP.atN (width xs) := by omega
    have n := Nat.mul_le_mul_left xs.length per
    rw [show 4*(xs.length+1)=xs.length+3*xs.length+4 by omega,Nat.add_mul,Nat.add_mul]
    omega

def minScan : List ℚ → Meter ℚ
  | [] => ⟨1,1⟩
  | x::xs =>
    let b := minScan xs
    let c := BitArithmeticFace.compareBits .le x b.val
    ⟨if c.val then x else b.val,b.cost+c.cost+4*BitArithmetic.workWidth (width (x,b.val))+15⟩

theorem minScan_exact (xs : List ℚ) : (minScan xs).val = minList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [minScan,ih,(BitArithmeticFace.comparison_implements .le x (minList xs)).1]
    change (if decide (x≤minList xs)=true then x else minList xs) = min x (minList xs)
    by_cases h : x≤minList xs
    · simp [h]
    · simp [h,min_eq_right (le_of_not_ge h)]

private theorem minWidth (xs : List ℚ) : width (minList xs) ≤ width xs+1 := by
  rcases List.mem_cons.mp (minList_mem xs) with e|hm
  · rw [e]; change 1 ≤ _; omega
  · have := width_le_of_mem hm; omega

theorem minScan_budget (N : ℕ) (xs : List ℚ) (h : width xs≤N) :
    (minScan xs).cost ≤ xs.length*(arithP.atN (N+1)+1)+1 := by
  induction xs with
  | nil => simp [minScan]
  | cons x xs ih =>
    change width x+1+width xs≤N at h
    have rest := ih (by omega)
    have w : width (x,minList xs) ≤ N+1 := by
      have := minWidth xs; change width x+width (minList xs)+1 ≤ _; omega
    have cmp := (BitArithmeticFace.min_implements x (minList xs)).2
    change (BitArithmeticFace.compareBits .le x (minList xs)).cost+4*BitArithmetic.workWidth (width (x,minList xs))+14 ≤
      arithP.atN (width (x,minList xs)) at cmp
    have z := cmp.trans (arithP.monotone w)
    simp only [minScan,minScan_exact,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem minList_implements (xs : List ℚ) : (minScan xs).val=minListC.val xs ∧ (minScan xs).cost≤minListC.cost xs := by
  refine ⟨minScan_exact xs,?_⟩
  have h := minScan_budget (width xs) xs (le_refl _)
  have n := length_le_width xs; have p := padding (width xs+1)
  change _ ≤ (xs.length+1)*arithP.atN (width xs+1)
  rw [Nat.add_mul,one_mul]
  rw [Nat.mul_add,mul_one] at h
  omega

end MostLikelyDelaunay.FaceCost
