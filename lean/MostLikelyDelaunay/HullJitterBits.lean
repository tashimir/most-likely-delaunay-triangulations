-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullJitterCoupling

set_option maxHeartbeats 800000

namespace MostLikelyDelaunay.HullJitterBits
open MeasureTheory ProbabilityTheory IncirclePolynomial HullAntiConcentration
open HullJitterCoupling HullJitterBall HullJitterGuard

def ballBits (h n : ℕ) := h+7+3*n
def tailBits (h n : ℕ) := ballBits h n+n+1
def radius (U h n : ℕ) := U+tailBits h n+2
def exponent (U s h n : ℕ) := 5+2*s+2*ballBits h n+2*radius U h n
def jitter (U s h n : ℕ) : ℚ := 1/2^exponent U s h n

private theorem majorant (n : ℕ) : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le

theorem size (U s h n : ℕ) : exponent U s h n=39+2*U+2*s+4*h+14*n := by
  unfold exponent radius tailBits ballBits;omega

theorem replace {I : Type*} [Fintype I] (c : I→Point) (s : I→ℝ) (U k h : ℕ)
    (num : 4≤Fintype.card I) {s₀ β : ℝ} (scale_bits : 1/(2:ℝ)^k ≤ s₀)
    (error_bits : 1/(2:ℝ)^h ≤ β) (small : β≤1) (lower : s₀≤1)
    (scale : ∀i,s i=0 ∨ s₀≤s i) (cap : ∀i,s i≤1) (centres : ∀i,boxed (c i) U)
    (separate : ∀ i j,i≠j → s i=0 → s j=0 → 1≤sqDist (c i) (c j))
    (anchors : ∀ i j l,i≠j → i≠l → j≠l → s i=0 → s j=0 → s l=0 →
      1≤|orient (c i) (c j) (c l)|) :
    let τ:=jitter U k h (Fintype.card I)
    0<τ ∧ τ≤1 ∧ (Measure.pi (fun _ : I=>standardPair)).real (changed c s (τ:ℝ)) < β :=by
  let N:=Fintype.card I
  have np : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by dsimp [N];omega)
  have positive : 0<(N:ℝ) :=by linarith
  have bp : 0<β := lt_of_lt_of_le (by positivity) error_bits
  have sp : 0<s₀ := lt_of_lt_of_le (by positivity) scale_bits
  let b:=β/(100*(N:ℝ)^3)
  have bpos : 0<b :=by dsimp [b];positivity
  have den : (100:ℝ)≤100*N^3 := by nlinarith only [one_le_pow₀ (n:=3) np]
  have bsmall : b<1 :=by apply (div_lt_one (by positivity)).mpr;linarith
  have ball : 1/(2:ℝ)^(ballBits h N)≤b :=by
    have eq : (2:ℝ)^(ballBits h N)=2^h*128*(2^N)^3 :=by
      unfold ballBits;rw [Nat.mul_comm 3 N,pow_add,pow_add,pow_mul];norm_num
    rw [eq,show b=β/(100*(N:ℝ)^3) from rfl,le_div_iff₀ (by positivity)]
    calc _ ≤ (1/(2:ℝ)^h) :=by
           have big := pow_le_pow_left₀ positive.le (majorant N) 3
           field_simp
           nlinarith only [big,show 0≤((2:ℝ)^N)^3 by positivity]
         _ ≤ _ :=error_bits
  let q:=tailBits h N
  have tail : (N:ℝ)/(2:ℝ)^q ≤ b :=by
    apply le_trans _ ball
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp [q,tailBits];rw [pow_add,pow_add,pow_one]
    nlinarith only [mul_le_mul_of_nonneg_right (majorant N) (show 0≤(2:ℝ)^(ballBits h N) by positivity),
      show 0≤(2:ℝ)^(ballBits h N)*2^N by positivity]
  have R : (U:ℝ)+((q:ℝ)+2)=(radius U h N:ℕ) :=by simp [radius,q];ring
  have dy := HullJitterTail.dyadic k (ballBits h N) (radius U h N) scale_bits ball
    (show (U:ℝ)+((q:ℝ)+2) ≤ 2^(radius U h N) from R ▸ majorant _) (by positivity)
  let τ:=jitter U k h N
  change 0<τ ∧ τ≤1 ∧ _ at dy
  have step : 32*(τ:ℝ)*((U:ℝ)+((q:ℝ)+2))^2≤s₀^2*b^2 :=dy.2.2
  have gap : s₀*b<1 :=by nlinarith only [mul_le_mul_of_nonneg_right lower bpos.le,bsmall]
  have sq : (s₀*b)^2<1 :=by simpa using (pow_lt_pow_left₀ gap (by positivity) (show 2≠0 by decide))
  have applied:=change_bound c s q (by unfold q tailBits;omega) num (Nat.cast_nonneg U) centres sp bpos
    (show 0<(τ:ℝ) by exact_mod_cast dy.1) (show (τ:ℝ)≤1 by exact_mod_cast dy.2.1) step scale cap
    (fun i j e ai aj=>sq.le.trans (separate i j e ai aj)) (fun i j l e f g ai aj al =>
      (show s₀^2*b^2<1 by rwa [←mul_pow]).trans_le (anchors i j l e f g ai aj al))
  have one : b≤β/100 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left den bp.le]
  have two : (N:ℝ)^3*b=β/100 :=by dsimp [b];field_simp
  have budget : (N:ℝ)^3*(b^2+b)+(N:ℝ)/2^q < β :=by
    have v : b^2≤b := by nlinarith only [mul_nonneg bpos.le (sub_nonneg.mpr bsmall.le)]
    nlinarith only [mul_le_mul_of_nonneg_left v (show 0≤(N:ℝ)^3 by positivity),two,tail,one,bp]
  exact ⟨dy.1,dy.2.1,applied.trans_lt budget⟩

end MostLikelyDelaunay.HullJitterBits
