-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.BitArithmeticWords
import Mathlib.Data.Rat.Lemmas

namespace MostLikelyDelaunay.BitArithmeticGCD

open BitArithmeticWords

def euclid (w : ℕ) : ℕ → ℕ → ℕ → Meter ℕ
  | 0,x,_ => ⟨x,w+1⟩
  | k+1,x,y =>
    if y=0 then ⟨x,2*w+2⟩ else
      let dm := divide (w+1) y w x
      let z := euclid w k y dm.val.2
      ⟨z.val,z.cost+dm.cost+3*w+8⟩

theorem euclid_cost (w k x y : ℕ) :
    (euclid w k x y).cost ≤ (34*(w+2)^2)*k+2*w+2 := by
  induction k generalizing x y with
  | zero => dsimp [euclid]; omega
  | succ k ih =>
    simp only [euclid]
    split
    · dsimp; omega
    · have h := ih y (divide (w+1) y w x).val.2
      rw [divide_cost,Nat.mul_succ]
      nlinarith only [h]

private theorem half_remainder {u v : ℕ} (vpos : 0<v) (lt : v<u) :
    2*(u%v) < u := by
  by_cases low : 2*v≤u
  · have r := Nat.mod_lt u vpos
    omega
  · have r := Nat.mod_lt u vpos
    have decomp := Nat.mod_add_div u v
    have one : u/v=1 := by
      apply Nat.le_antisymm
      · have : u/v<2 := (Nat.div_lt_iff_lt_mul vpos).2 (by omega)
        omega
      · exact (Nat.le_div_iff_mul_le vpos).2 (by omega)
    rw [one,Nat.mul_one] at decomp
    omega

private theorem gcdeq (a b : ℕ) : Nat.gcd b (a%b) = Nat.gcd a b := by
  rw [Nat.gcd_comm b (a%b),←Nat.gcd_rec b a,Nat.gcd_comm]

theorem euclid_exact (w k x y : ℕ) (xcap : x<2^w) (ycap : y<2^w) (small : y<2^k) :
    (euclid w (2*k+1) x y).val = Nat.gcd x y := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero] at small
    simp [euclid,show y=0 by omega]
  | succ k ih =>
    by_cases zero : y=0
    · subst y; simp [euclid]
    have yp : 0<y := by omega
    have wcap : 2*y≤2^(w+1) := by rw [pow_succ]; omega
    let r := x%y
    have rlow : r<y := Nat.mod_lt x yp
    have dm := divide_exact (w+1) y w x yp wcap xcap
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega,euclid]
    simp only [zero,↓reduceIte,dm]
    change (euclid w (2*k+1+1) y r).val = _
    by_cases zr : r=0
    · rw [euclid]
      simp only [zr,↓reduceIte]
      exact (by rw [←gcdeq x y]; change y=Nat.gcd y r; simp [zr])
    · have rp : 0<r := by omega
      have capr : 2*r≤2^(w+1) := by rw [pow_succ]; omega
      have dm' := divide_exact (w+1) r w y rp capr ycap
      have half := half_remainder rp rlow
      rw [pow_succ] at small
      have tail := ih r (y%r) (by omega) ((Nat.mod_lt y rp).trans (by omega)) (by omega)
      rw [euclid]
      simp only [zr,↓reduceIte,dm']
      exact tail.trans ((gcdeq y r).trans (gcdeq x y))

def signed (negative : Bool) (n : ℕ) : ℤ := if negative then -(n:ℤ) else (n:ℤ)

theorem restore (n : ℤ) : signed (decide (n<0)) n.natAbs = n := by
  by_cases h : n<0
  · simp [signed,h,Int.ofNat_natAbs_of_nonpos h.le]
  · simp [signed,h,Int.natAbs_of_nonneg (le_of_not_gt h)]

def normalize (w : ℕ) (n : ℤ) (d : ℕ) : Meter (ℤ × ℕ) :=
  if d=0 then ⟨(0,1),w+4⟩ else
    let z := euclid w (2*w+1) n.natAbs d
    let a := divide (w+1) z.val w n.natAbs
    let b := divide (w+1) z.val w d
    ⟨(signed (decide (n<0)) a.val.1,b.val.1),z.cost+a.cost+b.cost+5*w+10⟩

theorem normalize_cost (w : ℕ) (n : ℤ) (d : ℕ) :
    (normalize w n d).cost ≤ 200*(w+2)^3 := by
  unfold normalize
  split
  · nlinarith only [Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w*w*w)]
  · have h := euclid_cost w (2*w+1) n.natAbs d
    simp only [divide_cost]
    nlinarith only [h,Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w*w*w)]

theorem normalize_exact (w : ℕ) (n : ℤ) (d : ℕ) (hn : n.natAbs<2^w) (hd : d<2^w) :
    (normalize w n d).val = ((mkRat n d).num,(mkRat n d).den) := by
  by_cases dz : d=0
  · subst d; simp [normalize,mkRat]
  let g := Nat.gcd n.natAbs d
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (by omega)
  have small := Nat.le_of_dvd (by omega : 0<d) (Nat.gcd_dvd_right n.natAbs d)
  have cap : 2*g≤2^(w+1) := by rw [pow_succ]; change g≤d at small; omega
  have gspec := euclid_exact w w n.natAbs d hn hd hd
  unfold normalize
  simp only [dz,↓reduceIte,gspec]
  change (signed (decide (n<0)) (divide (w+1) g w n.natAbs).val.1,
    (divide (w+1) g w d).val.1) = _
  rw [divide_exact _ _ _ _ gp cap hn,divide_exact _ _ _ _ gp cap hd]
  rw [Rat.num_mkRat,Rat.den_mkRat,Nat.gcd_comm d n.natAbs]
  simp only [dz,↓reduceIte]
  change (signed (decide (n<0)) (n.natAbs/g),d/g)=(n/(g:ℤ),d/g)
  congr 1
  have dvd := Nat.gcd_dvd_left n.natAbs d
  change g∣n.natAbs at dvd
  by_cases neg : n<0
  · simp only [neg,decide_true,signed,↓reduceIte]
    rw [Int.natCast_ediv,Int.ofNat_natAbs_of_nonpos neg.le,
      Int.neg_ediv_of_dvd (Int.ofNat_dvd_left.mpr dvd),neg_neg]
  · simp [signed,neg,Int.natCast_ediv,Int.natAbs_of_nonneg (le_of_not_gt neg)]

end MostLikelyDelaunay.BitArithmeticGCD
