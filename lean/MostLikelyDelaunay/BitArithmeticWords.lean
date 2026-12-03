-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log

namespace MostLikelyDelaunay.BitArithmeticWords

structure Meter (α : Type) where
  val : α
  cost : ℕ

def ripple (inv : Bool) : ℕ → ℕ → ℕ → ℕ → Meter (ℕ × ℕ)
  | 0, _, _, c => ⟨(0,c), 2⟩
  | k+1, x, y, c =>
    let d := x%2 + (if inv then 1-y%2 else y%2) + c
    let a := ripple inv k (x/2) (y/2) (d/2)
    ⟨(2*a.val.1+d%2,a.val.2),a.cost+24⟩

theorem ripple_cost (inv : Bool) (k x y c : ℕ) :
    (ripple inv k x y c).cost = 24*k+2 := by
  induction k generalizing x y c with
  | zero => rfl
  | succ k ih => simp only [ripple,ih]; omega

theorem ripple_digits (inv : Bool) (k x y c : ℕ) (bit : c ≤ 1) :
    (ripple inv k x y c).val.1 < 2^k ∧ (ripple inv k x y c).val.2 ≤ 1 := by
  induction k generalizing x y c with
  | zero => exact ⟨by simp [ripple],bit⟩
  | succ k ih =>
    let d := x%2 + (if inv then 1-y%2 else y%2) + c
    have b : d/2 ≤ 1 := by dsimp only [d]; split <;> omega
    obtain ⟨lo,hi⟩ := ih (x/2) (y/2) (d/2) b
    change 2*(ripple inv k (x/2) (y/2) (d/2)).val.1+d%2 < 2^(k+1) ∧ _
    rw [pow_succ]
    exact ⟨by omega,hi⟩

theorem ripple_sum (k x y c : ℕ) (hx : x < 2^k) (hy : y < 2^k) :
    let a := (ripple false k x y c).val
    a.1 + 2^k*a.2 = x+y+c := by
  induction k generalizing x y c with
  | zero => simp only [pow_zero] at hx hy; simp [ripple,show x=0 by omega,show y=0 by omega]
  | succ k ih =>
    rw [pow_succ] at hx hy
    let d := x%2+y%2+c
    have h := ih (x/2) (y/2) (d/2) (by omega) (by omega)
    let a := (ripple false k (x/2) (y/2) (d/2)).val
    change a.1 + 2^k*a.2 = _ at h
    change 2*a.1 + d%2 + 2^(k+1)*a.2 = x+y+c
    rw [show 2^(k+1)*a.2 = 2*(2^k*a.2) by ring]
    have dd : d=x%2+y%2+c := rfl
    omega

theorem ripple_difference (k x y c : ℕ) (hx : x < 2^k) (hy : y < 2^k) :
    let a := (ripple true k x y c).val
    a.1 + 2^k*a.2 + y + 1 = x+2^k+c := by
  induction k generalizing x y c with
  | zero => simp only [pow_zero] at hx hy; simp [ripple,show x=0 by omega,show y=0 by omega,Nat.add_comm]
  | succ k ih =>
    rw [pow_succ] at hx hy
    let d := x%2+(1-y%2)+c
    have h := ih (x/2) (y/2) (d/2) (by omega) (by omega)
    let a := (ripple true k (x/2) (y/2) (d/2)).val
    change a.1 + 2^k*a.2 + y/2 + 1 = _ at h
    change 2*a.1 + d%2 + 2^(k+1)*a.2 + y + 1 = x+2^(k+1)+c
    rw [show 2^(k+1)*a.2 = 2*(2^k*a.2) by ring,pow_succ]
    have dd : d=x%2+(1-y%2)+c := rfl
    omega

theorem compare_sub (k x y : ℕ) (hx : x < 2^k) (hy : y < 2^k) :
    let a := (ripple true k x y 1).val
    (a.2=1 ↔ y≤x) ∧ (y≤x → a.1=x-y) := by
  let a := (ripple true k x y 1).val
  obtain ⟨h0,h1⟩ := ripple_digits true k x y 1 (by decide)
  change a.1 < _ at h0
  change a.2 ≤ _ at h1
  have h := ripple_difference k x y 1 hx hy
  change a.1 + 2^k*a.2 + y + 1 = _ at h
  rcases (show a.2=0 ∨ a.2=1 by omega) with z | o
  · simp only [z,mul_zero,add_zero] at h
    change (a.2=1 ↔ y≤x) ∧ (y≤x → a.1=x-y)
    omega
  · simp only [o,mul_one] at h
    change (a.2=1 ↔ y≤x) ∧ (y≤x → a.1=x-y)
    omega

theorem add_exact (k x y : ℕ) (small : x+y < 2^k) :
    (ripple false k x y 0).val.1=x+y := by
  have h := ripple_sum k x y 0 (by omega) (by omega)
  obtain ⟨_,carry⟩ := ripple_digits false k x y 0 (by decide)
  rcases (show (ripple false k x y 0).val.2=0 ∨ (ripple false k x y 0).val.2=1 by omega) with z | o
  · simpa [z] using h
  · simp only [o,mul_one,add_zero] at h
    omega

def multiply (w x : ℕ) : ℕ → ℕ → Meter ℕ
  | 0, _ => ⟨0,2⟩
  | k+1, y =>
    let a := multiply w x k (y/2)
    let z := ripple false w (2*a.val) (if y%2=0 then 0 else x) 0
    ⟨z.val.1,a.cost+z.cost+6*w+8⟩

theorem multiply_cost (w x k y : ℕ) :
    (multiply w x k y).cost = (30*w+10)*k+2 := by
  induction k generalizing y with
  | zero => simp [multiply]
  | succ k ih => simp only [multiply,ripple_cost,ih]; ring

theorem multiply_exact (w x k y : ℕ) (hy : y < 2^k) (cap : x*y < 2^w) :
    (multiply w x k y).val = x*y := by
  induction k generalizing y with
  | zero => simp only [pow_zero] at hy; simp [multiply,show y=0 by omega]
  | succ k ih =>
    rw [pow_succ] at hy
    have h := ih (y/2) (by omega) ((Nat.mul_le_mul_left x (Nat.div_le_self ..)).trans_lt cap)
    simp only [multiply,h]
    have iden : 2*(x*(y/2)) + (if y%2=0 then 0 else x) = x*y := by
      have bits := Nat.mod_add_div y 2
      split <;> rename_i b
      · rw [b] at bits; nlinarith only [congrArg (x*·) bits]
      · have : y%2=1 := by omega
        rw [this] at bits; nlinarith only [congrArg (x*·) bits]
    exact (add_exact w _ _ (iden ▸ cap)).trans iden

def divide (w d : ℕ) : ℕ → ℕ → Meter (ℕ × ℕ)
  | 0,_ => ⟨(0,0),2⟩
  | k+1,x =>
    let a := divide w d k (x/2)
    let r := 2*a.val.2+x%2
    let z := ripple true w r d 1
    let big := z.val.2=1
    ⟨(2*a.val.1+(if big then 1 else 0),if big then z.val.1 else r),a.cost+z.cost+6*w+8⟩

theorem divide_cost (w d k x : ℕ) :
    (divide w d k x).cost = (30*w+10)*k+2 := by
  induction k generalizing x with
  | zero => simp [divide]
  | succ k ih => simp only [divide,ripple_cost,ih]; ring

theorem divide_repr (w d k x : ℕ) (hd : 0 < d) (space : 2*d ≤ 2^w) (hx : x < 2^k) :
    let a := (divide w d k x).val
    a.2 < d ∧ x = d*a.1+a.2 := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; exact ⟨hd,by simp [divide,show x=0 by omega]⟩
  | succ k ih =>
    rw [pow_succ] at hx
    let a := (divide w d k (x/2)).val
    let r := 2*a.2+x%2
    obtain ⟨rem,e⟩ := ih (x/2) (by omega)
    change a.2 < d at rem
    change x/2=d*a.1+a.2 at e
    have bound : r < 2*d := by dsimp [r]; omega
    have cmp := compare_sub w r d (bound.trans_le space) (by omega)
    let z := (ripple true w r d 1).val
    change (z.2=1 ↔ _) ∧ (_ → z.1=r-d) at cmp
    change (if z.2=1 then z.1 else r) < d ∧
      x = d*(2*a.1+(if z.2=1 then 1 else 0))+(if z.2=1 then z.1 else r)
    by_cases big : d≤r
    · simp only [cmp.1.mpr big,ite_true,cmp.2 big]
      constructor
      · omega
      · have diff := Nat.sub_add_cancel big
        have eqr : r = 2*a.2+x%2 := rfl
        have bits := Nat.mod_add_div x 2
        rw [e] at bits
        nlinarith only [bits,diff,eqr]
    · have neg := mt cmp.1.mp big
      simp [neg]
      constructor
      · omega
      · have bits := Nat.mod_add_div x 2
        rw [e] at bits
        dsimp only [r]
        nlinarith only [bits]

theorem divide_exact (w d k x : ℕ) (hd : 0 < d) (space : 2*d ≤ 2^w) (hx : x < 2^k) :
    (divide w d k x).val = (x/d,x%d) := by
  obtain ⟨rem,h⟩ := divide_repr w d k x hd space hx
  let a := (divide w d k x).val
  change a.2<d at rem
  change x=d*a.1+a.2 at h
  change a = _
  rw [h]
  simp [Nat.mul_add_div hd,Nat.div_eq_of_lt rem,Nat.mod_eq_of_lt rem]

end MostLikelyDelaunay.BitArithmeticWords
