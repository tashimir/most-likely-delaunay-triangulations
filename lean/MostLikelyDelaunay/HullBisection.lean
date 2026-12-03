-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullExecutable

namespace MostLikelyDelaunay.HullBisection
open RationalClearanceBits HullEdgePolynomial HullExecutable

def point (S : ℚ) (j k : ℕ) := S*j/2^k

def index (eval : ℚ→ℚ) (target S : ℚ) : ℕ→ℕ
  | 0=>0
  | k+1=>
    let j:=index eval target S k
    if eval (point S (2*j+1) (k+1))≤target then 2*j+1 else 2*j

def scale (eval : ℚ→ℚ) (target S : ℚ) (k : ℕ) := point S (2*index eval target S k+1) (k+1)

theorem index_lt (eval : ℚ→ℚ) (target S : ℚ) (k : ℕ) : index eval target S k < 2^k := by
  induction k with
  | zero=>simp [index]
  | succ k h=>rw [index,pow_succ];split <;> omega

private theorem left (S : ℚ) (j k : ℕ) : point S (2*j) (k+1)=point S j k := by
  simp only [point,Nat.cast_mul,Nat.cast_ofNat,pow_succ];ring

private theorem right (S : ℚ) (j k : ℕ) : point S (2*j+1+1) (k+1)=point S (j+1) k := by
  simpa only [show 2*j+1+1=2*(j+1) by omega] using left S (j+1) k

private theorem inside {S : ℚ} (hs : 0<S) {i k : ℕ} (h : i≤2^k) :
    0≤point S i k ∧ point S i k≤S := by
  constructor
  · unfold point;positivity
  · unfold point;rw [div_le_iff₀ (by positivity)]; gcongr;exact_mod_cast h

theorem scale_inside (eval : ℚ→ℚ) (target : ℚ) {S : ℚ} (hs : 0<S) (k : ℕ) :
    0<scale eval target S k ∧ scale eval target S k≤S := by
  have h:=index_lt eval target S k
  constructor
  · unfold scale point;positivity
  · apply (inside hs _).2
    rw [pow_succ];omega

private theorem bracket (eval : ℚ→ℚ) (f : ℚ→ℝ) (target : ℚ) {S : ℚ} (hs : 0<S)
    {η : ℝ} (he : 0≤η) (approx : ∀x, 0<x→x≤S→|f x-(eval x:ℝ)|≤η)
    (lo : f 0≤target) (hi : (target:ℝ)≤f S) (k : ℕ) :
    let j:=index eval target S k
    f (point S j k)≤target+η ∧ (target:ℝ)-η≤f (point S (j+1) k) := by
  induction k with
  | zero=>simp only [index,point,Nat.cast_zero,mul_zero,pow_zero,Nat.zero_add,
      Nat.cast_one,mul_one,div_one];constructor <;> linarith
  | succ k ih=>
    let j:=index eval target S k
    let m:=point S (2*j+1) (k+1)
    have valid:=scale_inside eval target hs k
    obtain ⟨el,eu⟩:=abs_le.mp (approx m valid.1 valid.2)
    change f (point S (if eval m≤target then 2*j+1 else 2*j) (k+1))≤target+η ∧ _
    by_cases c : eval m≤target
    · have cr : (eval m:ℝ)≤target := by exact_mod_cast c
      change f (point S (if eval m≤target then 2*j+1 else 2*j) (k+1))≤target+η ∧
        (target:ℝ)-η≤f (point S ((if eval m≤target then 2*j+1 else 2*j)+1) (k+1))
      simp only [c,↓reduceIte,right];exact ⟨by change f m≤_;linarith,ih.2⟩
    · have cr : (target:ℝ)<eval m := by exact_mod_cast lt_of_not_ge c
      change f (point S (if eval m≤target then 2*j+1 else 2*j) (k+1))≤target+η ∧
        (target:ℝ)-η≤f (point S ((if eval m≤target then 2*j+1 else 2*j)+1) (k+1))
      simp only [c,↓reduceIte,left];exact ⟨ih.1,by change _≤f m;linarith⟩

theorem error (eval : ℚ→ℚ) (f : ℚ→ℝ) (target : ℚ) {S : ℚ} (hs : 0<S)
    {η L : ℝ} (he : 0≤η) (approx : ∀x, 0<x→x≤S→|f x-(eval x:ℝ)|≤η)
    (lo : f 0≤target) (hi : (target:ℝ)≤f S)
    (modulus : ∀x y:ℚ,0≤x→x≤y→y≤S→f y-f x≤L*((y:ℝ)-x)) (k : ℕ) :
    |f (scale eval target S k)-(target:ℝ)|≤η+L*(S:ℝ)/2^(k+1) := by
  let j:=index eval target S k
  let l:=point S j k;let r:=point S (j+1) k;let m:=scale eval target S k
  have bound:=index_lt eval target S k
  have lv := inside hs (show j≤2^k from bound.le)
  have rv := inside hs (show j+1≤2^k from bound)
  have mv := scale_inside eval target hs k
  have M : m-l=S/2^(k+1) ∧ r-m=S/2^(k+1) := by
    dsimp only [m,l,r,scale,point,j]
    push_cast
    rw [pow_succ]
    constructor <;> field_simp <;> ring
  have d : 0≤S/2^(k+1) := by positivity
  have aa:=modulus l m lv.1 (by linarith [M.1]) mv.2
  have bb:=modulus m r mv.1.le (by linarith [M.2]) rv.2
  have ml : (m:ℝ)-l=S/2^(k+1) := by exact_mod_cast M.1
  have rm : (r:ℝ)-m=S/2^(k+1) := by exact_mod_cast M.2
  rw [ml,←mul_div_assoc] at aa;rw [rm,←mul_div_assoc] at bb
  obtain ⟨al,br⟩:=bracket eval f target hs he approx lo hi k
  change f l≤_ at al
  change _≤f r at br
  change |f m-(target:ℝ)|≤_
  rw [abs_le];constructor <;> linarith

theorem scale_bits (eval : ℚ→ℚ) (target S : ℚ) (k b : ℕ) (hS : bounded S b) :
    bounded (scale eval target S k) (b+(k+1)+(k+1)) := by
  have ji : 2*index eval target S k+1 ≤ 2^(k+1) := by
    have h:=index_lt eval target S k;rw [pow_succ];omega
  have denom := PlacementCostExpr.nat_bounded (n:=2^(k+1)) (Nat.le_refl (2^(k+1)))
  simpa only [scale,point,Nat.cast_pow,Nat.cast_ofNat] using
    divide (times_bound hS (PlacementCostExpr.nat_bounded ji)) denom

end MostLikelyDelaunay.HullBisection
