-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.GeometricPrecision
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory Set

namespace MostLikelyDelaunay.LogConfinement

def TailLaw (q : ℕ → ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ γ : ℚ, 0 < γ ∧ ∀ s : ℕ, 1 ≤ s → q s ≤ C / (s : ℝ)^(γ : ℝ)

def Confines (q : ℕ → ℝ) : Prop :=
  ∃ B k : ℕ, 1 ≤ B ∧ 1 ≤ k ∧ ∀ n : ℕ, 1 ≤ n → 1/2 ≤ (1-q ((B*n)^k))^n

private theorem bernoulli_converse {q : ℝ} (hq : 0≤q) (h1 : q≤1) (n : ℕ)
    (h : 1/2 ≤ (1-q)^n) : (n:ℝ)*q ≤ 1 := by
  have hplus := one_add_mul_le_pow (show -2≤q by linarith) n
  have fac : (1+q)*(1-q)≤1 := by nlinarith [sq_nonneg q]
  have prod : (1+q)^n*(1-q)^n≤1 := by
    rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) fac
  have half := mul_le_mul_of_nonneg_left h (show 0≤1+(n:ℝ)*q by positivity)
  have comp := mul_le_mul_of_nonneg_right hplus (pow_nonneg (sub_nonneg.mpr h1) n)
  linarith only [half,comp,prod]

theorem tail_to_confines {q : ℕ → ℝ} (law : TailLaw q) : Confines q := by
  obtain ⟨C,hC,γ,hγ,H⟩ := law
  have hg : (0:ℝ)<γ := by exact_mod_cast hγ
  obtain ⟨k,hk⟩ := exists_nat_gt (γ:ℝ)⁻¹
  have hk0 : 0<k := by exact_mod_cast (inv_pos.mpr hg).trans hk
  refine ⟨2*C,k,by omega,hk0,fun n hn => ?_⟩
  let x := (2*C*n:ℕ)
  have hx : 1≤x := by change 0<2*C*n; positivity
  have hxr : (1:ℝ)≤x := by exact_mod_cast hx
  have hkg : 1≤(k:ℝ)*(γ:ℝ) := by
    have := (inv_lt_iff_one_lt_mul₀ hg).1 hk
    linarith
  have power : (x:ℝ) ≤ ((x^k:ℕ):ℝ)^(γ:ℝ) := by
    push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    simpa using Real.rpow_le_rpow_of_exponent_le hxr hkg
  have H' := H (x^k) (show 0<x^k by positivity)
  have x0 : (0:ℝ)<x := by positivity
  have rare := H'.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg C) x0 power)
  have cross := (le_div_iff₀ x0).1 rare
  have xn : (x:ℝ)=2*C*n := by dsimp [x]; push_cast; ring
  rw [xn] at cross
  have Cpos : 0<(C:ℝ) := by exact_mod_cast hC
  have small : (n:ℝ)*q (x^k)≤1/2 := by
    by_contra! bad; nlinarith only [cross,mul_pos Cpos (sub_pos.mpr bad)]
  have low : -2 ≤ -(q (x^k)) := by
    have nr : (1:ℝ)≤n := by exact_mod_cast hn
    by_contra! big; nlinarith only [big,small,mul_nonneg (sub_nonneg.mpr nr) (show 0≤q (x^k) by linarith)]
  have b := one_add_mul_le_pow low n
  change 1/2≤(1-q (x^k))^n
  simpa only [← sub_eq_add_neg] using (show 1/2≤(1 + -q (x^k))^n by linarith only [small,b])

theorem confines_to_tail {q : ℕ → ℝ} (nonneg : ∀ s, 0≤q s) (unit : ∀ s, q s≤1)
    (mono : Antitone q) (conf : Confines q) : TailLaw q := by
  obtain ⟨B,k,hB,hk,H⟩ := conf
  have kb : (0:ℝ)<k := by exact_mod_cast hk
  have bb : (0:ℝ)<B := by exact_mod_cast hB
  refine ⟨2*B,by omega,(k:ℚ)⁻¹,by positivity,fun s hs => ?_⟩
  have sr : 0<(s:ℝ) := by exact_mod_cast hs
  let y := (s:ℝ)^((k:ℝ)⁻¹)/(B:ℝ)
  let n := ⌊y⌋₊
  have y0 : 0≤y := by dsimp [y]; positivity
  have flo : (n:ℝ)≤y := Nat.floor_le y0
  have up : y < (n:ℝ)+1 := Nat.lt_floor_add_one y
  have rootpos : 0<(s:ℝ)^((k:ℝ)⁻¹) := by positivity
  have lo : (B:ℝ)*n ≤ (s:ℝ)^((k:ℝ)⁻¹) := by dsimp [y] at flo; linarith only [(le_div_iff₀ bb).1 flo]
  have hi : (s:ℝ)^((k:ℝ)⁻¹) ≤ (n+1)*B := by dsimp [y] at up; exact ((div_lt_iff₀ bb).1 up).le
  have kn : (B*n)^k ≤ s := by
    have raised := pow_le_pow_left₀ (by positivity : 0≤(B:ℝ)*n) lo k
    have eq : ((s:ℝ)^((k:ℝ)⁻¹))^k=(s:ℝ) := by rw [← Real.rpow_natCast,Real.rpow_inv_rpow sr.le kb.ne']
    rw [eq] at raised
    exact_mod_cast raised
  have nq : (n:ℝ)*q s ≤ 1 := by
    by_cases pos : 1≤n
    · exact (mul_le_mul_of_nonneg_left (mono kn) (Nat.cast_nonneg n)).trans
        (bernoulli_converse (nonneg _) (unit _) n (H n pos))
    · have : n=0 := by omega
      simp [this]
  push_cast
  apply (le_div_iff₀ rootpos).2
  have hh := mul_le_mul_of_nonneg_left hi (nonneg s)
  nlinarith only [hh,mul_nonneg bb.le (sub_nonneg.mpr nq),mul_nonneg bb.le (sub_nonneg.mpr (unit s))]

theorem tail_iff_confines {q : ℕ → ℝ} (nonneg : ∀ s, 0≤q s) (unit : ∀ s,q s≤1)
    (mono : Antitone q) : TailLaw q ↔ Confines q :=
  ⟨tail_to_confines,confines_to_tail nonneg unit mono⟩

end MostLikelyDelaunay.LogConfinement
