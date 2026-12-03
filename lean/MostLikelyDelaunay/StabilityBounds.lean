-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.RationalClearanceBits
import MostLikelyDelaunay.GeometricPrecision
import MostLikelyDelaunay.DecisionPerturbation

namespace MostLikelyDelaunay.StabilityBounds
open RationalClearanceBits

inductive Expr (I : Type*) where
  | var (i : I)
  | add (p q : Expr I)
  | sub (p q : Expr I)
  | mul (p q : Expr I)

def Expr.eval {K : Type*} [Ring K] (x : I → K) : Expr I → K
  | .var i => x i
  | .add p q => p.eval x + q.eval x
  | .sub p q => p.eval x - q.eval x
  | .mul p q => p.eval x * q.eval x

def Expr.bits (B : ℕ) : Expr I → ℕ
  | .var _ => B+1
  | .add p q | .sub p q | .mul p q => p.bits B+q.bits B+1

private theorem widen {v : ℚ} {i j : ℕ} (h : bounded v i) (ij : i≤j) : bounded v j :=
  h.trans (Nat.pow_le_pow_right (by decide) ij)

theorem evaluated {B : ℕ} {x : I → ℚ} (bound : ∀ i,bounded (x i) B) (p : Expr I) :
    bounded (p.eval x) (p.bits B) := by
  induction p with
  | var i => exact widen (bound i) (Nat.le_succ _)
  | add p q hp hq => exact plus hp hq
  | sub p q hp hq => exact minus hp hq
  | mul p q hp hq => exact widen (times_bound hp hq) (Nat.le_succ _)

private theorem abs_cast {x : ℚ} {B : ℕ} (h : bounded x B) : |(x:ℝ)|≤(2:ℝ)^B := by
  have t : |x|≤(2:ℚ)^B := (RationalClearance.magnitude x).trans (by exact_mod_cast h)
  exact_mod_cast t

private theorem away {x : ℚ} {B : ℕ} (h : bounded x B) (nz : x≠0) : 1≤(2:ℝ)^B*|(x:ℝ)| := by
  have inv := abs_cast (divide (x:=1) (A:=0) (by change 1 ≤ 2^0; decide) h)
  have hr : (0:ℝ)< |(x:ℝ)| := abs_pos.mpr (by exact_mod_cast nz)
  push_cast at inv
  rw [abs_div,abs_one,Nat.zero_add] at inv
  simpa only [mul_comm] using (div_le_iff₀ hr).1 inv

private structure Delta (a b H δ : ℝ) : Prop where
  left : |a|≤H
  right : |b|≤H
  error : |b-a|≤H*δ

private theorem grow {A B : ℝ} (a : 1≤A) (b : 1≤B) : A+B ≤ 2*(A*B) := by
  nlinarith only [mul_le_mul_of_nonneg_left a (by linarith : 0≤B),
    mul_le_mul_of_nonneg_left b (by linarith : 0≤A)]

private theorem linear {a b c d A B δ : ℝ} (p : Delta a b A δ) (q : Delta c d B δ)
    (hA : 1≤A) (hB : 1≤B) (hδ : 0≤δ) :
    Delta (a+c) (b+d) (2*(A*B)) δ ∧ Delta (a-c) (b-d) (2*(A*B)) δ := by
  have h := grow hA hB
  have err := (add_le_add p.error q.error).trans ((add_mul A B δ).symm.le.trans (mul_le_mul_of_nonneg_right h hδ))
  refine ⟨⟨(abs_add_le ..).trans ((add_le_add p.left q.left).trans h),
    (abs_add_le ..).trans ((add_le_add p.right q.right).trans h),?_⟩,
    ⟨(abs_sub ..).trans ((add_le_add p.left q.left).trans h),
    (abs_sub ..).trans ((add_le_add p.right q.right).trans h),?_⟩⟩
  · rw [show (b+d)-(a+c)=(b-a)+(d-c) by ring]
    exact (abs_add_le ..).trans err
  · rw [show (b-d)-(a-c)=(b-a)-(d-c) by ring]
    exact (abs_sub ..).trans err

private theorem product {a b c d A B δ : ℝ} (p : Delta a b A δ) (q : Delta c d B δ)
    (hA : 1≤A) (hB : 1≤B) (hδ : 0≤δ) : Delta (a*c) (b*d) (2*(A*B)) δ := by
  have positive : 0≤A*B := mul_nonneg (by linarith) (by linarith)
  constructor
  · rw [abs_mul]
    exact (mul_le_mul p.left q.left (abs_nonneg _) (by linarith)).trans (by linarith)
  · rw [abs_mul]
    exact (mul_le_mul p.right q.right (abs_nonneg _) (by linarith)).trans (by linarith)
  · rw [show b*d-a*c = (b-a)*d+a*(d-c) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have u := mul_le_mul p.error q.right (abs_nonneg _) (mul_nonneg (by linarith) hδ)
    have v := mul_le_mul p.left q.error (abs_nonneg _) (by linarith)
    linarith only [u,v]

private theorem propagate {B : ℕ} {x : I→ℚ} {y : I→ℝ} {δ : ℝ}
    (bound : ∀ i,bounded (x i) B) (move : ∀ i,|y i-(x i:ℝ)|≤δ) (hd : 0≤δ) (small : δ≤1) (p : Expr I) :
    Delta ((p.eval x:ℚ):ℝ) (p.eval y) ((2:ℝ)^(p.bits B)) δ := by
  induction p with
  | var i =>
    have pos : 1≤(2:ℝ)^B := one_le_pow₀ (by norm_num)
    have u := abs_cast (bound i)
    have err := move i
    have v : |y i|≤δ+(2:ℝ)^B := (by
      calc |y i| = |(y i-(x i:ℝ))+(x i:ℝ)| := by ring_nf
           _ ≤ _ := (abs_add_le ..).trans (add_le_add err u))
    dsimp only [Expr.bits,Expr.eval];rw [pow_succ]
    exact ⟨by linarith,by linarith,err.trans (le_mul_of_one_le_left hd (by linarith))⟩
  | add p q hp hq | sub p q hp hq | mul p q hp hq =>
    have u : 1≤(2:ℝ)^(p.bits B) := one_le_pow₀ (by norm_num)
    have v : 1≤(2:ℝ)^(q.bits B) := one_le_pow₀ (by norm_num)
    dsimp only [Expr.bits,Expr.eval]
    rw [pow_succ,pow_add,mul_comm _ 2]
    push_cast
    first | exact (linear hp hq u v hd).1 | exact (linear hp hq u v hd).2 | exact product hp hq u v hd

def sameSign (a b : ℝ) : Prop := (0<a ↔ 0<b) ∧ (a<0 ↔ b<0)

theorem preserves {B K : ℕ} {x : I→ℚ} {y : I→ℝ} {δ : ℝ}
    (bound : ∀ i,bounded (x i) B) (move : ∀ i,|y i-(x i:ℝ)|≤δ) (hd : 0≤δ) (small : δ≤1)
    (safe : ((2:ℝ)^K)^2*δ<1) (p : Expr I) (cap : p.bits B≤K) (nz : p.eval x≠0) :
    sameSign ((p.eval x:ℚ):ℝ) (p.eval y) := by
  have lb:=away (widen (evaluated bound p) cap) nz
  have diff:=(propagate bound move hd small p).error
  have mono : (2:ℝ)^(p.bits B)≤2^K := pow_le_pow_right₀ (by norm_num) cap
  have diff':=diff.trans (mul_le_mul_of_nonneg_right mono hd)
  have scaled:=mul_le_mul_of_nonneg_left diff' (by positivity : 0≤(2:ℝ)^K)
  have h : |p.eval y-((p.eval x:ℚ):ℝ)|< |((p.eval x:ℚ):ℝ)| := by
    apply lt_of_mul_lt_mul_left (a:=(2:ℝ)^K) _ (by positivity)
    nlinarith only [scaled,safe,lb]
  rcases lt_or_gt_of_ne (show ((p.eval x:ℚ):ℝ)≠0 by exact_mod_cast nz) with neg|pos
  · rw [abs_of_neg neg,abs_lt] at h; unfold sameSign; constructor <;> constructor <;> intro _ <;> linarith
  · rw [abs_of_pos pos,abs_lt] at h; unfold sameSign; constructor <;> constructor <;> intro _ <;> linarith

end MostLikelyDelaunay.StabilityBounds
