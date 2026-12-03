-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullEdgeBits
import MostLikelyDelaunay.HullMomentRounding
import MostLikelyDelaunay.NormalSampler

namespace MostLikelyDelaunay.HullOracle
open MeasureTheory ProbabilityTheory HullEdgePolynomial HullQuadraticMoments
open HullConditional HullAntiConcentration HullCapIntegral HullCapTail
open NormalCDF TaylorBounds NormalSampler HullMomentRounding

def word (A B : ℚ) (n : ℕ) := max (max A.num.natAbs.size B.num.natAbs.size) (n+1).size

private theorem rat_bound (x : ℚ) {b : ℕ} (h : x.num.natAbs.size≤b) : |(x:ℝ)|≤2^b := by
  have num : x.num.natAbs≤2^b := (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) h)
  have asQ : (x:ℝ)=(x.num:ℝ)/(x.den:ℝ) := (Rat.cast_def x).symm.symm
  rw [asQ,abs_div,abs_of_nonneg (by positivity : 0≤(x.den:ℝ)),div_le_iff₀ (by exact_mod_cast x.pos)]
  have nn : |(x.num:ℝ)|≤2^b := by
    simpa only [Int.cast_natCast,Int.cast_abs,Int.natCast_natAbs] using
      (show ((x.num.natAbs:ℤ):ℝ)≤2^b by exact_mod_cast num)
  exact nn.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast x.pos))

def stable_precision (q : ℕ) := q+5

noncomputable def approximate (e : Edge) (n U q : ℕ) : ℚ :=
  let j:=stable_precision q
  let R:=radius (j+2)
  let c:=reduce (D e) (approximation e R (degree (budget U R (j+2))))
  value c.1 c.2 n j (word c.1 c.2 n)/evaluator (2^j) e.shift

private theorem ratio {I P z p v δ : ℝ} (p0 : 1/4≤p) (p1 : p≤1) (sm : 0≤δ) (tiny : δ≤1/8)
    (mass : |I|≤p) (T : |(I-P)/p|≤δ) (rounding : |P-z|≤δ) (cdf : |p-v|≤δ) :
    |I/p-z/v|≤24*δ := by
  have pp : 0<p := by linarith
  have vp : 1/8≤v := by linarith [(abs_le.mp cdf).2]
  have pos : 0<v := by linarith
  have w : |I/p|≤1 := by rw [abs_div,abs_of_pos pp,div_le_iff₀ pp,one_mul];exact mass
  have quad : |I-P|≤δ := by
    rw [abs_div,abs_of_pos pp,div_le_iff₀ pp] at T
    exact T.trans ((mul_le_mul_of_nonneg_left p1 sm).trans_eq (mul_one _))
  have identity : I/p-z/v=((I/p)*(v-p)+(I-P)+(P-z))/v := by field_simp;ring
  rw [identity,abs_div,abs_of_pos pos,div_le_iff₀ pos]
  have tr:= (abs_add_le ((I/p)*(v-p)+(I-P)) (P-z)).trans (add_le_add (abs_add_le ..) le_rfl)
  rw [abs_mul,abs_sub_comm v p] at tr
  have er: |I/p| * |p-v|≤δ := (mul_le_mul w cdf (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  nlinarith only [tr,er,rounding,quad,mul_nonneg sm (sub_nonneg.mpr vp)]

theorem accuracy (e : Edge) {n : ℕ} (sq : D e=n) (nz : 0<n) {U : ℕ}
    (bound : Bounds (frame e (Real.sqrt n)) U) (scale : 0<e.scale) (shift : |(e.shift:ℝ)|≤1/4)
    (q : ℕ) :
    let F:=frame e (Real.sqrt n)
    |(∫ z in opened F,capMass F z ∂standardPair)/standardPair.real (opened F)-
      (approximate e n U q:ℝ)|≤1/(2:ℝ)^q := by
  dsimp only
  let j:=stable_precision q
  let R:=radius (j+2)
  let k:=degree (budget U R (j+2))
  let r:=Real.sqrt n
  let F:=frame e r
  let p:=standardPair.real (opened F)
  let I:=∫ z in opened F,capMass F z ∂standardPair
  let c:=reduce (D e) (approximation e R k)
  let w:=word c.1 c.2 n
  let P:=alpha^4*((c.1:ℝ)+r*(c.2:ℝ))
  let z:ℝ:=value c.1 c.2 n j w
  let v:ℝ:=evaluator (2^j) e.shift
  let δ:ℝ:=1/(2:ℝ)^j
  have dn : D e≠0 := by rw [sq];exact_mod_cast nz.ne'
  have rp : 0<r := Real.sqrt_pos.mpr (by exact_mod_cast nz)
  have rr : r^2=(D e:ℝ) := by rw [sq];exact Real.sq_sqrt (by positivity)
  have orient : |F.tangent.1*F.normal.2-F.tangent.2*F.normal.1|=1 := by
    have dn' : (D e:ℝ)≠0 := by exact_mod_cast dn
    have D_eq : (D e:ℝ)=(e.dx:ℝ)^2+(e.dy:ℝ)^2 := by simp [D]
    have eq : F.tangent.1*F.normal.2-F.tangent.2*F.normal.1= -1 := by
      simp only [F,frame,Rat.cast_div,Rat.cast_neg]
      field_simp
      linear_combination -((e.dx:ℝ)^2+(e.dy:ℝ)^2)*rr+(D e:ℝ)*D_eq
    rw [eq];norm_num
  have T : |(I-P)/p|≤δ := by
    have h:=conditional_error F bound (by exact rp) (by change 0<(e.scale:ℝ);exact_mod_cast scale) orient shift j
    dsimp only at h
    have eq:=HullEdgePolynomial.integral e R k rr dn
    dsimp only at eq
    change |(I- _)/p|≤δ at h
    rw [eq] at h
    exact h
  have sizeA : c.1.num.natAbs.size≤w := (le_max_left ..).trans (le_max_left ..)
  have sizeB : c.2.num.natAbs.size≤w := (le_max_right ..).trans (le_max_left ..)
  have root : r≤2^w := by
    have l : n+1≤2^w := (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..))
    have s : r≤(n:ℝ)+1 := by dsimp [r];nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),sq_nonneg (n:ℝ)]
    exact s.trans (by exact_mod_cast l)
  have rounded : |P-z|≤δ := by
    rw [abs_sub_comm]
    dsimp only [P,z,δ,r]
    rw [mul_comm (Real.sqrt (n:ℝ)) (c.2:ℝ)]
    exact error c.1 c.2 n j w (rat_bound _ sizeA) (rat_bound _ sizeB) root
  let : IsProbabilityMeasure standardPair := inferInstanceAs
    (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  have mass : |I|≤p := by
    simpa [I,p,Real.norm_eq_abs] using norm_setIntegral_le_of_norm_le_const (μ:=standardPair)
      (s:=opened F) (f:=capMass F) (C:=(1:ℝ)) (measure_lt_top _ _)
      (fun x _=>by simp [capMass,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg])
  have op : p=phi e.shift := opening_probability F
  have p0 : 1/4≤p := by
    have l:=lipschitz (e.shift:ℝ) 0;rw [at_zero,sub_zero,abs_le] at l;rw [op];linarith [l.1]
  have tiny : δ≤1/8 := by
    have x : 3≤j := by dsimp [j,stable_precision];omega
    apply one_div_le_one_div_of_le (by norm_num)
    exact (show (8:ℝ)=2^3 by norm_num) ▸ pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) x
  have open_err : |p-v|≤δ := by
    rw [op,abs_sub_comm]
    have h:=evaluator_error (show 0<2^j by positivity) e.shift
      (shift.trans (by unfold NormalQuantiles.cutoff;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) (2^j).size]))
    apply h.trans
    dsimp [δ];push_cast;apply one_div_le_one_div_of_le (by positivity);nlinarith [show (0:ℝ)≤2^j by positivity]
  have est:=ratio p0 (show p≤1 from measureReal_le_one) (show 0≤δ by dsimp [δ];positivity) tiny mass T rounded open_err
  change |I/p-((value c.1 c.2 n j w / evaluator (2^j) e.shift:ℚ):ℝ)|≤_
  rw [Rat.cast_div]
  refine est.trans ?_
  dsimp [δ,j,stable_precision];rw [pow_add];field_simp;norm_num

end MostLikelyDelaunay.HullOracle
