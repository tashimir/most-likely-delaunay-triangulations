-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.BitArithmeticGCD

namespace MostLikelyDelaunay.BitArithmeticSigned

open BitArithmeticWords BitArithmeticGCD

def difference (w x y : ℕ) : Meter ℤ :=
  let a := ripple true w x y 1
  let b := ripple true w y x 1
  ⟨if a.val.2=1 then (a.val.1:ℤ) else -(b.val.1:ℤ), a.cost+b.cost+2*w+4⟩

theorem difference_exact (w x y : ℕ) (hx : x<2^w) (hy : y<2^w) :
    (difference w x y).val=(x:ℤ)-y := by
  have p := compare_sub w x y hx hy
  have q := compare_sub w y x hy hx
  by_cases h : y≤x
  · simp [difference,p.1.mpr h,p.2 h,Int.ofNat_sub h]
  · have hn := mt p.1.mp h
    have h' : x≤y := by omega
    simp [difference,hn,q.2 h',Int.ofNat_sub h']

theorem difference_cost (w x y : ℕ) : (difference w x y).cost=50*w+8 := by
  simp only [difference,ripple_cost]; ring

def plus (w : ℕ) (x y : ℤ) : Meter ℤ :=
  let a := ripple false w x.natAbs y.natAbs 0
  let negx := decide (x<0)
  let negy := decide (y<0)
  let d := if negx then difference w y.natAbs x.natAbs else difference w x.natAbs y.natAbs
  ⟨if negx=negy then signed negx a.val.1 else d.val,a.cost+d.cost+4*w+9⟩

theorem plus_exact (w : ℕ) (x y : ℤ) (cap : x.natAbs+y.natAbs<2^w) :
    (plus w x y).val=x+y := by
  have a := add_exact w _ _ cap
  have dx := difference_exact w x.natAbs y.natAbs (by omega) (by omega)
  have dy := difference_exact w y.natAbs x.natAbs (by omega) (by omega)
  by_cases sx : x<0 <;> by_cases sy : y<0
  all_goals simp [plus,sx,sy,a,dx,dy,signed]
  all_goals (try rw [abs_of_neg (by omega : x<0)]); (try rw [abs_of_neg (by omega : y<0)])
  all_goals (try rw [abs_of_nonneg (by omega : 0≤x)]); (try rw [abs_of_nonneg (by omega : 0≤y)])
  all_goals omega

theorem plus_cost (w : ℕ) (x y : ℤ) : (plus w x y).cost=78*w+19 := by
  simp only [plus,ripple_cost]
  split <;> rw [difference_cost] <;> ring

def times (w : ℕ) (x y : ℤ) : Meter ℤ :=
  let p := multiply w x.natAbs w y.natAbs
  ⟨signed (xor (decide (x<0)) (decide (y<0))) p.val,p.cost+3*w+8⟩

theorem times_exact (w : ℕ) (x y : ℤ) (hy : y.natAbs<2^w) (cap : x.natAbs*y.natAbs<2^w) :
    (times w x y).val=x*y := by
  have p := multiply_exact w x.natAbs w y.natAbs hy cap
  by_cases sx : x<0 <;> by_cases sy : y<0
  all_goals simp [times,signed,sx,sy,p]
  all_goals (try rw [abs_of_neg (by omega : x<0)]); (try rw [abs_of_neg (by omega : y<0)])
  all_goals (try rw [abs_of_nonneg (by omega : 0≤x)]); (try rw [abs_of_nonneg (by omega : 0≤y)])
  all_goals ring

theorem times_cost (w : ℕ) (x y : ℤ) : (times w x y).cost=(30*w+10)*w+3*w+10 := by
  simp only [times,multiply_cost]; ring

end MostLikelyDelaunay.BitArithmeticSigned
