-- Supports "How misleading can the centres be?" in the paper.
import MostLikelyDelaunay.CentreRank
import MostLikelyDelaunay.RankSample

open MeasureTheory Filter
open scoped Topology

namespace MostLikelyDelaunay.RemarksSampling
open LineDensity
open Reduction TypeMaximum RationalMode TieWitness RankConclusion
open RankPerturb

noncomputable section

def CentreOrSample {n N : ℕ} (rule : (Fin N → Vector (n+n)) → Faces n) : Prop :=
  ∀ x, rule x = Fallback.faces n ∨
    ∃ i, TypeClassifier.classify (sites (x i)) = some (rule x)

def success {n N : ℕ} (a : Vector (n+n)) (rule : (Fin N → Vector (n+n)) → Faces n)
    (T : Faces n) : ℝ :=
  (Measure.pi (fun _ : Fin N => joint a 1)).real {x | rule x = T}

private theorem zero_of_invalid {n : ℕ} (a : Vector (n+n)) {T : Faces n}
    (bad : ¬ Fallback.Valid T) : prob a T = 0 := by
  have empty : event T = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun x h => bad (Fallback.valid_observed (sites x) h)
  simp [prob, empty]

theorem prob_lt {n : ℕ} {a : Vector (n+n)} {L : ℝ} (h : MeasuresRank a L) (T : Faces n) :
    prob a T < 3 / ((n-1).factorial : ℝ) := by
  simp only [MeasuresRank] at h
  obtain ⟨_, _, _, _, cap⟩ := h
  by_cases v : Fallback.Valid T
  · have modal : prob a T ≤ optimum (prob a) := Finset.le_sup' (prob a) ((mem_types T).2 v)
    exact modal.trans_lt cap
  · rw [zero_of_invalid a v]
    positivity

theorem centre_not_mode {n : ℕ} {a : Vector (n+n)} {L : ℝ} (h : MeasuresRank a L)
    {t : Faces n} (mode : ∀ s ∈ types n, s ≠ t → prob a s < prob a t) :
    Fallback.faces n ≠ t := by
  rintro rfl
  simp only [MeasuresRank] at h
  obtain ⟨_, _, count, _, _⟩ := h
  have pos : 0 < Nat.card {T : Faces n // Fallback.Valid T ∧
      prob a (Fallback.faces n) < prob a T} := by
    have := Nat.factorial_pos (n-1)
    omega
  obtain ⟨⟨T, v, lt⟩⟩ := (Nat.card_pos_iff.mp pos).1
  have ne : T ≠ Fallback.faces n := fun e => by
    rw [e] at lt
    exact lt_irrefl _ lt
  exact lt_asymm lt (mode T ((mem_types T).2 v) ne)

theorem sampling_bound {n N : ℕ} {a : Vector (n+n)} {L : ℝ} (h : MeasuresRank a L)
    {rule : (Fin N → Vector (n+n)) → Faces n} (allowed : CentreOrSample rule) (np : 0 < N)
    {T : Faces n} (ne : Fallback.faces n ≠ T) :
    success a rule T ≤ 1 - (1 - prob a T) ^ N ∧ 1 - (1 - prob a T) ^ N ≤ N * prob a T ∧
      success a rule T < 3 * N / ((n-1).factorial : ℝ) := by
  have b := RankSample.observed_bound a T _ ne rule allowed
  exact ⟨b.1, b.2, RankSample.factorial_ceiling a T _ ne rule allowed np (prob_lt h T)⟩

theorem samples_needed {n N : ℕ} {a : Vector (n+n)} {L : ℝ} (h : MeasuresRank a L)
    {rule : (Fin N → Vector (n+n)) → Faces n} (allowed : CentreOrSample rule) (np : 0 < N)
    {T : Faces n} (ne : Fallback.faces n ≠ T) {δ : ℝ} (hδ : δ ≤ success a rule T) :
    δ * (n-1).factorial / 3 < N := by
  have s := hδ.trans_lt (sampling_bound h allowed np ne).2.2
  have F : (0 : ℝ) < (n-1).factorial := by positivity
  rw [lt_div_iff₀ F] at s
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]
  linarith

theorem remark : ∃ L : ℝ, ∀ᶠ n : ℕ in atTop,
    (MeasuresRank (means n) L ∧
      ∀ (N : ℕ) (rule : (Fin N → Vector (n+n)) → Faces n), CentreOrSample rule → 0 < N →
        ∀ T, Fallback.faces n ≠ T →
          success (means n) rule T < 3 * N / ((n-1).factorial : ℝ)) ∧
    ∀ U ∈ 𝓝 (means n), ∃ q : Fin (n+n) → ℚ, ∃ t ∈ types n,
      let b : Vector (n+n) := fun i => (q i : ℝ)
      b ∈ U ∧ MeasuresRank b L ∧ (∀ s ∈ types n, s ≠ t → prob b s < prob b t) ∧
      Fallback.faces n ≠ t ∧
      ∀ (N : ℕ) (rule : (Fin N → Vector (n+n)) → Faces n), CentreOrSample rule → 0 < N →
        success b rule t ≤ 1 - (1 - prob b t) ^ N ∧ 1 - (1 - prob b t) ^ N ≤ N * prob b t ∧
        success b rule t < 3 * N / ((n-1).factorial : ℝ) ∧
        ∀ δ : ℝ, δ ≤ success b rule t → δ * (n-1).factorial / 3 < N := by
  obtain ⟨L, hL⟩ := CentreRank.centre_rank
  refine ⟨L, hL.mono fun n hn => ⟨⟨hn.1, fun N rule allowed np T ne =>
    (sampling_bound hn.1 allowed np ne).2.2⟩, fun U nu => ?_⟩⟩
  obtain ⟨q, hU, rank, t, tm, mode⟩ := hn.2 U nu
  have ne := centre_not_mode rank mode
  exact ⟨q, t, tm, hU, rank, mode, ne, fun N rule allowed np =>
    ⟨(sampling_bound rank allowed np ne).1, (sampling_bound rank allowed np ne).2.1,
      (sampling_bound rank allowed np ne).2.2,
      fun δ hδ => samples_needed rank allowed np ne hδ⟩⟩

private theorem frac_bits (k d : ℕ) (hd : 0 < d) :
    ((k : ℚ) / d).den ≤ d ∧ ((k : ℚ) / d).num.natAbs ≤ k := by
  rw [Rat.natCast_div_eq_divInt]
  constructor
  · have h := Rat.den_dvd (k : ℤ) (d : ℤ)
    have h' : (Rat.divInt (k : ℤ) (d : ℤ)).den ∣ d := by exact_mod_cast h
    exact Nat.le_of_dvd hd h'
  · rcases Nat.eq_zero_or_pos k with rfl | kp
    · simp
    · have h := Rat.num_dvd (k : ℤ) (show (d : ℤ) ≠ 0 by exact_mod_cast hd.ne')
      have h' := Int.natAbs_dvd_natAbs.mpr h
      simp only [Int.natAbs_natCast] at h'
      exact Nat.le_of_dvd kp h'

private theorem coordinate_frac (n : ℕ) (i : Fin (n+n)) :
    ∃ k : ℕ, k ≤ n ^ 2 ∧
      rationalCoordinates n i = (k : ℚ) / ((n.factorial ^ 3 : ℕ) : ℚ) := by
  induction i using Fin.addCases with
  | left j =>
    refine ⟨j.val + 1, ?_, ?_⟩
    · have := j.isLt
      nlinarith
    · simp only [rationalCoordinates, Fin.append_left]
      push_cast
      ring
  | right j =>
    refine ⟨(j.val + 1) ^ 2, Nat.pow_le_pow_left (by have := j.isLt; omega) 2, ?_⟩
    simp only [rationalCoordinates, Fin.append_right]
    push_cast
    ring

theorem coordinate_bits (n : ℕ) (i : Fin (n+n)) :
    let q := rationalCoordinates n i
    means n i = (q : ℝ) ∧ q.den ≤ n ^ (3 * n) ∧ q.num.natAbs ≤ n ^ 2 ∧
      Nat.size q.den ≤ 3 * n * (Nat.log 2 n + 1) ∧
      Nat.size q.num.natAbs ≤ 2 * (Nat.log 2 n + 1) := by
  intro q
  have npos : 0 < n := by have := i.isLt; omega
  obtain ⟨k, kle, hq⟩ := coordinate_frac n i
  have dpos : 0 < n.factorial ^ 3 := pow_pos (Nat.factorial_pos n) 3
  obtain ⟨dle, kle'⟩ := frac_bits k _ dpos
  rw [← hq] at dle kle'
  have den : q.den ≤ n ^ (3 * n) := by
    refine dle.trans ?_
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.factorial_le_pow n) 3
  have num : q.num.natAbs ≤ n ^ 2 := kle'.trans kle
  have two := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  refine ⟨(congrFun (rational_means n) i).symm, den, num, ?_, ?_⟩
  · rw [Nat.size_le]
    refine den.trans_lt ?_
    calc n ^ (3 * n) < (2 ^ (Nat.log 2 n).succ) ^ (3 * n) :=
          Nat.pow_lt_pow_left two (by omega)
      _ = 2 ^ (3 * n * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]
  · rw [Nat.size_le]
    refine num.trans_lt ?_
    calc n ^ 2 < (2 ^ (Nat.log 2 n).succ) ^ 2 := Nat.pow_lt_pow_left two (by norm_num)
      _ = 2 ^ (2 * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]

end
end MostLikelyDelaunay.RemarksSampling
