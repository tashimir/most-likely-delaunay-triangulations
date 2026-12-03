-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.SamplerEvaluator
import MostLikelyDelaunay.NormalBins
import MostLikelyDelaunay.GridTheorem

namespace MostLikelyDelaunay.QuantilePhi
open WordMachine TMCall LayoutCode BinaryOps RationalMachine
open SamplerLoop SamplerSeries NormalCDF NormalScale
open TaylorBounds (degree)
open MeasureTheory (measureReal_nonneg measureReal_le_one)

def sizeN : Op N ℕ :=
  let c := DigitList.unpack.comp length
  ⟨fun x => x.n.size, c.tm, fun x => by rw [c.run]; exact congrArg enc (Nat.size_eq_bits_len x.n)⟩

def ratN : Op N ℚ :=
  lift ((var.pair (konst (N.mk 0))).pair (konst (N.mk 1))) (fun z : N => (z.n : ℚ))
    (by intro z; exact ⟨Nat.one_ne_zero, by change ((z.n:ℚ)-0)/1 = _; simp⟩)

theorem ratN_val (Q : ℕ) : ratN.val (N.mk Q) = (Q : ℚ) := rfl

def termsB : Op ℕ ℕ :=
  let square := (var.pair var).comp CellCandidates.mulU
  (((square.add square).add var).add var).add (konst 8)

theorem termsB_val (b : ℕ) : termsB.val b = degree b + 1 := by
  change b*b+b*b+b+b+8 = 2*b^2+2*b+7+1
  ring

def taylor : Op (N × ℚ) ℚ :=
  let b : Op (N × ℚ) ℕ := (fst.comp sizeN).add (konst 6)
  let n := b.comp termsB
  let num := (snd.pair n).comp sums
  let den := ((b.comp rational).pair n).comp sums
  add (konst (1/2)) (divQ num (mul (konst 2) den))

theorem taylor_val (Q : ℕ) (x : ℚ) :
    taylor.val (N.mk Q, x) = NormalSampler.evaluator Q x := by
  change 1/2+partialSum x (termsB.val (Q.size+6))/
    (2*partialSum ((Q.size+6:ℕ):ℚ) (termsB.val (Q.size+6))) = _
  rw [termsB_val]
  rfl

theorem evaluator_error {Q : ℕ} (hQ : 0 < Q) (x : ℚ) (hx : |(x:ℝ)| ≤ normBound Q) :
    |(NormalSampler.evaluator Q x : ℝ) - phi x| ≤ 1/(16*(Q:ℝ)) := by
  have bound : Q ≤ 2^(normBound Q) :=
    (Nat.lt_size_self Q).le.trans (Nat.pow_le_pow_right (by decide) (by unfold normBound; omega))
  apply accurate hQ
  · intro r hr
    rw [abs_sub_comm]
    simpa only [area, neg_div] using TaylorIntegral.integralQ_error (normBound Q) Q
      (by unfold normBound; omega) hQ bound r hr
  · exact hx

def value (Q : ℕ) (x : ℚ) : ℚ :=
  if (normBound Q : ℚ) ≤ x then 1
  else if x ≤ -(normBound Q : ℚ) then 0
  else NormalSampler.evaluator Q x

theorem value_eq {Q : ℕ} {x : ℚ} (hx : |x| < normBound Q) :
    value Q x = NormalSampler.evaluator Q x := by
  obtain ⟨lo, hi⟩ := abs_lt.mp hx
  unfold value
  rw [ite_eq_right (not_le.mpr hi), ite_eq_right (not_le.mpr lo)]

theorem error {Q : ℕ} (hQ : 0 < Q) (x : ℚ) :
    |(value Q x : ℝ) - phi x| ≤ 1/(16*(Q:ℝ)) := by
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have tl := tail hQ
  have le : 1/(128*(Q:ℝ)) ≤ 1/(16*(Q:ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have p0 : 0 ≤ phi x := measureReal_nonneg
  have p1 : phi x ≤ 1 := measureReal_le_one
  unfold value
  split_ifs with h1 h2
  · have m : phi (normBound Q) ≤ phi x :=
      NormalBins.strict_phi.monotone (by exact_mod_cast h1)
    rw [Rat.cast_one, abs_le]
    constructor <;> linarith
  · have m : phi x ≤ phi (-(normBound Q : ℝ)) :=
      NormalBins.strict_phi.monotone (by exact_mod_cast h2)
    rw [symmetry] at m
    rw [Rat.cast_zero, abs_le]
    constructor <;> linarith
  · apply evaluator_error hQ
    have lo : -((normBound Q : ℕ) : ℝ) ≤ x := by exact_mod_cast (not_le.mp h2).le
    have hi : (x : ℝ) ≤ (normBound Q : ℕ) := by exact_mod_cast (not_le.mp h1).le
    exact abs_le.mpr ⟨lo, hi⟩

theorem error_le {Q : ℕ} (hQ : 0 < Q) (x : ℚ) : |(value Q x : ℝ) - phi x| ≤ 1/(Q:ℝ) := by
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  exact (error hQ x).trans (one_div_le_one_div_of_le hQr (by linarith))

def cdf : Op (N × ℚ) ℚ :=
  let b : Op (N × ℚ) ℚ := ((fst.comp sizeN).add (konst 6)).comp rational
  branch (leQ b snd) (konst 1) (branch (leQ snd (neg b)) (konst 0) taylor)

theorem cdf_val (Q : ℕ) (x : ℚ) : cdf.val (N.mk Q, x) = value Q x := by
  have e : cdf.val (N.mk Q, x) =
      if decide (((normBound Q : ℕ) : ℚ) ≤ x) = true then (1:ℚ)
      else if decide (x ≤ -((normBound Q : ℕ) : ℚ)) = true then 0
      else taylor.val (N.mk Q, x) := rfl
  rw [e, taylor_val]
  unfold value
  simp only [decide_eq_true_eq]

theorem input_length (Q : ℕ) (x : ℚ) :
    (enc (N.mk Q, x)).length = 2*Q.size+1+(enc x).length := by
  rw [len_pair]
  change 2*Q.bits.length+1+_ = _
  rw [Nat.size_eq_bits_len]

theorem input_le (Q : ℕ) (x : ℚ) :
    (enc (N.mk Q, x)).length+1 ≤ 5*(Q.size+x.num.natAbs.size+x.den.size+1) := by
  rw [input_length]
  have h := (rat_sizes x).2.2
  omega

theorem cdf_halts : ∃ (R : Routine) (C d : ℕ), ∀ (Q : ℕ) (x : ℚ),
    GridTheorem.Halted R (enc (N.mk Q, x))
      (C*(Q.size+x.num.natAbs.size+x.den.size+1)^d) (enc (value Q x)) := by
  obtain ⟨C, d, time⟩ := CellHalting.polynomial_steps cdf.tm
  refine ⟨CellHalting.routine cdf.tm, C*5^d, d, fun Q x => ?_⟩
  obtain ⟨n, last, hn, path, halt, out⟩ := time (enc (N.mk Q, x)) []
  refine ⟨n, last, ?_, path, halt, out.trans ((cdf.run _).trans (congrArg enc (cdf_val Q x)))⟩
  calc n ≤ C*((enc (N.mk Q, x)).length+([]:Word).length+1)^d := hn
    _ ≤ C*(5*(Q.size+x.num.natAbs.size+x.den.size+1))^d := by
        gcongr
        simpa only [List.length_nil, Nat.add_zero] using input_le Q x
    _ = C*5^d*(Q.size+x.num.natAbs.size+x.den.size+1)^d := by rw [mul_pow, Nat.mul_assoc]

theorem cdf_bits : ∃ C d : ℕ, ∀ (Q : ℕ) (x : ℚ),
    (enc (value Q x)).length ≤ C*(Q.size+x.num.natAbs.size+x.den.size+1)^d := by
  obtain ⟨C, d, h⟩ := WordMachine.cost cdf.tm
  refine ⟨C*5^d, d, fun Q x => ?_⟩
  have run := h (enc (N.mk Q, x)) []
  rw [cdf.run, cdf_val] at run
  calc (enc (value Q x)).length ≤ C*((enc (N.mk Q, x)).length+([]:Word).length+1)^d := by omega
    _ ≤ C*(5*(Q.size+x.num.natAbs.size+x.den.size+1))^d := by
        gcongr
        simpa only [List.length_nil, Nat.add_zero] using input_le Q x
    _ = C*5^d*(Q.size+x.num.natAbs.size+x.den.size+1)^d := by rw [mul_pow, Nat.mul_assoc]

end MostLikelyDelaunay.QuantilePhi
