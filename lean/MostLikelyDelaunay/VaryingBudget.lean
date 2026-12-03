-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.VaryingPlacement
import MostLikelyDelaunay.SamplingBudget
import MostLikelyDelaunay.LatticeNormalize

namespace MostLikelyDelaunay.VaryingBudget
open StabilityPrecision LayoutCode BinaryOps
open RationalClearanceBits

abbrev Sizes := ℕ × ℕ × ℕ
def cert : Op Sizes ℕ:=((konst 100).pair (fst.add (konst 1))).comp LatticeNormalize.mulU
def expn : Op Sizes ℕ:=
  let b:=snd.L.add (konst 2)
  ((((cert.add cert).add b).add b).add snd.R).add (konst 10)
def inversePower : Op ℕ ℚ:=
  (((konst (N.mk 1)).pair (konst (N.mk 0))).pair BinarySearch.power).comp RationalMachine.asRat
def directPower : Op ℕ ℚ:=
  ((BinarySearch.power.pair (konst (N.mk 0))).pair (konst (N.mk 1))).comp RationalMachine.asRat

def program : Op Sizes (ℚ × ℚ × ℚ):=
  (cert.comp inversePower).pair ((cert.comp directPower).pair (expn.comp inversePower))

private theorem inverse (k : ℕ) : inversePower.val k=1/(2:ℚ)^k :=by
  change ((1:ℚ)-0)/(2^k:ℕ)=_
  simp

private theorem direct (k : ℕ) : directPower.val k=(2:ℚ)^k :=by
  change ((2^k:ℕ)-0:ℚ)/1=_
  simp

theorem evaluated (B R T : ℕ) : program.val (B,R,T)=
    (1/(2:ℚ)^certBits B,(2:ℚ)^certBits B,dyadic B (R+2) T) :=by
  change (inversePower.val (certBits B),directPower.val (certBits B),inversePower.val (exponent B (R+2) T))=_
  simp only [inverse,direct,dyadic]

private theorem caps {r t : ℚ} (_hr : 0≤r) (br : bounded r R) (ht : 0<t) (bt : bounded t T) :
    (r:ℝ)+2≤(2:ℝ)^(R+2) ∧ 1/(2:ℝ)^T≤(t:ℝ) :=by
  have rr : r≤(2:ℚ)^R :=by
    rw [←Rat.num_div_den r]
    apply (div_le_iff₀ (by positivity)).2
    have n : (r.num:ℚ)≤(2:ℚ)^R :=by exact_mod_cast (Int.le_natAbs.trans (Int.ofNat_le.mpr (max_le_iff.mp br).1))
    exact n.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast r.pos))
  have den : (t.den:ℚ)≤(2:ℚ)^T :=by exact_mod_cast (max_le_iff.mp bt).2
  have num : (1:ℚ)≤t.num :=by
    have pos:=Rat.num_pos.mpr ht
    exact_mod_cast (show (1:ℤ)≤t.num by omega)
  have tt:1/(2:ℚ)^T≤t :=by
    calc 1/(2:ℚ)^T ≤1/(t.den:ℚ):=one_div_le_one_div_of_le (by exact_mod_cast t.pos) den
         _ ≤ (t.num:ℚ)/(t.den:ℚ):=div_le_div_of_nonneg_right num (by positivity)
         _ = _ :=Rat.num_div_den t
  constructor
  · have h:(r:ℝ)≤(2:ℝ)^R:=by exact_mod_cast rr
    rw [pow_add]
    nlinarith only [h,one_le_pow₀ (n:=R) (by norm_num : (1:ℝ)≤2)]
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 tt

theorem calibration (B : ℕ) {R T : ℕ} {r τ : ℚ} (hr : 0≤r) (cap : bounded r R)
    (ht : 0<τ) (tol : bounded τ T) :
    let σ : ℝ:=dyadic B (R+2) T
    let K : ℝ:=2^certBits B
    0<σ ∧ σ≤min ((1/K)/400) (τ:ℝ)/(2*K*((r:ℝ)+2)^2) ∧
    σ*((r:ℝ)+2) ≤ (1/K)/(800*K) ∧ (1/K)/(800*K)≤1/800 ∧
    σ*((r:ℝ)+2)≤1 ∧ K^2*(σ*((r:ℝ)+2))<1 ∧ 320*σ*((r:ℝ)+2)^2≤τ :=by
  intro σ K
  obtain ⟨rc,tc⟩:=caps hr cap ht tol
  have posR : (0:ℝ)≤r :=by exact_mod_cast hr
  have main:=all_budgets (B:=B) posR rc tc tc
  let v:ℝ:=2^(R+2)
  let z:ℝ:=2^T
  have k1:1≤K:=one_le_pow₀ (by norm_num)
  have z1:1≤z:=one_le_pow₀ (by norm_num)
  have kp:0<K:=by linarith
  have vp:0<v:=by dsimp [v];positivity
  have zp:0<z:=by linarith
  have sa:σ = 1/(K^2*v^2*z*1024) :=by
    dsimp [σ,dyadic]
    push_cast
    simp only [exponent,pow_add,K,v,z,pow_two]
    norm_num
    ring
  have r2 : 2≤(r:ℝ)+2 := by linarith
  have sq : ((r:ℝ)+2)^2≤v^2 :=pow_le_pow_left₀ (by linarith) rc 2
  have dv : (r:ℝ)+2≤v^2 :=by nlinarith only [sq,r2,sq_nonneg (r:ℝ)]
  have posDen:0<2*K*((r:ℝ)+2)^2 :=by positivity
  have right : σ*(2*K*((r:ℝ)+2)^2) ≤1/z :=by
    rw [sa,div_mul_eq_mul_div,one_mul]
    apply (div_le_div_iff₀ (by positivity) zp).2
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq kp.le) zp.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_self_pow₀ k1 (n:=2) (by decide)) (sq_nonneg v)) zp.le,
      mul_pos (mul_pos kp (sq_pos_of_pos vp)) zp]
  have left : σ*(2*K*((r:ℝ)+2)^2) ≤(1/K)/400 :=by
    rw [sa,div_mul_eq_mul_div,one_mul,div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg K),
      mul_le_mul_of_nonneg_left z1 (mul_nonneg (sq_nonneg K) (sq_nonneg v)),
      mul_pos (sq_pos_of_pos kp) (sq_pos_of_pos vp)]
  have d : σ*((r:ℝ)+2)≤(1/K)/(800*K) :=by
    rw [sa,div_mul_eq_mul_div,one_mul,div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left dv (sq_nonneg K),mul_le_mul_of_nonneg_left z1 (mul_nonneg (sq_nonneg K) (sq_nonneg v)),
      mul_pos (sq_pos_of_pos kp) (sq_pos_of_pos vp)]
  refine ⟨main.1,(le_div_iff₀ posDen).2 (le_min left (right.trans tc)),d,?_,
    main.2.1,main.2.2.1,main.2.2.2.1⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [k1,sq_nonneg (K-1)])

end MostLikelyDelaunay.VaryingBudget
