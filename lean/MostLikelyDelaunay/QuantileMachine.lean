-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.QuantileSearch
import MostLikelyDelaunay.GaussianBins

namespace MostLikelyDelaunay.QuantileMachine
open WordMachine TMCall LayoutCode BinaryOps RationalMachine
open NormalSearch NormalCDF
open QuantilePhi (ratN)
open QuantileSearch (inverse inverse_val search_bits)
open NormalQuantiles (cutoff depth target)

def machine : Op (N × N) ℚ :=
  let mid : Op (N × N) ℚ := divQ (add (snd.comp ratN) (konst (1/2))) (fst.comp ratN)
  (fst.pair mid).comp inverse

def rep (q j : ℕ) : ℚ :=
  (NormalQuantiles.representative (QuantilePhi.value q) q j).point.value

theorem machine_val (q j : ℕ) : machine.val (N.mk q, N.mk j) = rep q j := by
  change inverse.val (N.mk q, ((j:ℚ)+1/2)/(q:ℚ)) = _
  rw [inverse_val]
  rfl

theorem rep_inside {q : ℕ} (hq : 2 ≤ q) (j : Fin q) :
    (j:ℝ)/q < phi (rep q j) ∧ phi (rep q j) < ((j:ℝ)+1)/q :=
  NormalQuantiles.interior hq j (QuantilePhi.value q)
    (fun r _ => QuantilePhi.error (by omega) r)

theorem rep_bits (q j : ℕ) :
    (rep q j).num.natAbs.size ≤ 3*q.size+8 ∧ (rep q j).den.size ≤ 2*q.size+7 :=
  search_bits (QuantilePhi.value q) q (target q j) (1/(8*(q:ℚ)))

theorem search_congr (A A' : ℚ → ℚ) (v τ : ℚ) (K : ℕ)
    (agree : ∀ r : ℚ, |r| ≤ K → A r = A' r)
    (s : ℕ) (a : ℤ) (n : ℕ) (fits : |a|+(K:ℤ) ≤ (K:ℤ)*2^s) :
    search A v τ K s a n = search A' v τ K s a n := by
  induction n generalizing s a with
  | zero => rfl
  | succ n ih =>
    have pt : |NormalSearch.Dyadic.value ⟨a,s⟩| ≤ (K:ℚ) := by
      have ha : |a| ≤ (K:ℤ)*2^s := by linarith [Int.natCast_nonneg K]
      have hq : |(a:ℚ)| ≤ (K:ℚ)*2^s := by exact_mod_cast ha
      have p : (0:ℚ) < 2^s := by positivity
      simp only [NormalSearch.Dyadic.value]
      rw [abs_div, abs_of_pos p, div_le_iff₀ p]
      exact hq
    have two : |(2:ℤ)| = 2 := abs_of_nonneg (by decide)
    have kk : |(K:ℤ)| = K := abs_of_nonneg (Int.natCast_nonneg K)
    have up : |2*a+(K:ℤ)|+K ≤ K*2^(s+1) := by
      have h := abs_add_le (2*a) (K:ℤ)
      rw [abs_mul, two, kk] at h
      rw [pow_succ]; linarith
    have down : |2*a-(K:ℤ)|+K ≤ K*2^(s+1) := by
      have h := abs_sub (2*a) (K:ℤ)
      rw [abs_mul, two, kk] at h
      rw [pow_succ]; linarith
    simp only [search, agree _ pt, ih _ _ up, ih _ _ down]

theorem rep_eq {q j : ℕ} (hj : j < q) : rep q j = GaussianBins.rep q ⟨j, hj⟩ := by
  have agree : ∀ r : ℚ, |r| ≤ (cutoff q : ℚ) →
      QuantilePhi.value q r = NormalSampler.evaluator q r := by
    intro r hr
    apply QuantilePhi.value_eq
    have : ((cutoff q : ℕ) : ℚ) < (NormalScale.normBound q : ℕ) := by
      unfold cutoff NormalScale.normBound
      push_cast
      linarith
    exact hr.trans_lt this
  change (search (QuantilePhi.value q) (target q j) (1/(8*(q:ℚ))) (cutoff q) 0 0
      (depth q)).point.value =
    (search (NormalSampler.evaluator q) (target q j) (1/(8*(q:ℚ))) (cutoff q) 0 0
      (depth q)).point.value
  rw [search_congr _ _ _ _ _ agree 0 0 _ (by simp)]

theorem input_length (q j : ℕ) : (enc (N.mk q, N.mk j)).length = 2*q.size+1+j.size := by
  rw [SamplerLoop.len_pair]
  change 2*q.bits.length+1+j.bits.length = _
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]

theorem halts : ∃ (R : Routine) (C d : ℕ), ∀ q j : ℕ, j ≤ q →
    GridTheorem.Halted R (enc (N.mk q, N.mk j)) (C*(q.size+1)^d) (enc (rep q j)) := by
  obtain ⟨C, d, time⟩ := CellHalting.polynomial_steps machine.tm
  refine ⟨CellHalting.routine machine.tm, C*3^d, d, fun q j hj => ?_⟩
  obtain ⟨n, last, hn, path, halt, out⟩ := time (enc (N.mk q, N.mk j)) []
  refine ⟨n, last, ?_, path, halt,
    out.trans ((machine.run _).trans (congrArg enc (machine_val q j)))⟩
  have hs : j.size ≤ q.size := Nat.size_le_size hj
  calc n ≤ C*((enc (N.mk q, N.mk j)).length+([]:Word).length+1)^d := hn
    _ ≤ C*(3*(q.size+1))^d := by
        gcongr
        rw [input_length, List.length_nil]
        omega
    _ = C*3^d*(q.size+1)^d := by rw [mul_pow, Nat.mul_assoc]

theorem generation : ∃ (R : Routine) (C d : ℕ), ∀ q j : ℕ, 2 ≤ q → (hj : j < q) →
    GridTheorem.Halted R (enc (N.mk q, N.mk j)) (C*(q.size+1)^d) (enc (rep q j)) ∧
    (j:ℝ)/q < phi (rep q j) ∧ phi (rep q j) < ((j:ℝ)+1)/q ∧
    (rep q j).num.natAbs.size ≤ 3*q.size+8 ∧ (rep q j).den.size ≤ 2*q.size+7 ∧
    rep q j = GaussianBins.rep q ⟨j, hj⟩ := by
  obtain ⟨R, C, d, h⟩ := halts
  refine ⟨R, C, d, fun q j hq hj => ⟨h q j hj.le, ?_⟩⟩
  have ins := rep_inside hq ⟨j, hj⟩
  exact ⟨ins.1, ins.2, (rep_bits q j).1, (rep_bits q j).2, rep_eq hj⟩

end MostLikelyDelaunay.QuantileMachine
