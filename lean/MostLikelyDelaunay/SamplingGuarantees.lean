-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.EmpiricalSelection

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.SamplingGuarantees

theorem atom_error {F Fprev H Hprev η : ℝ}
    (here : |F-H|≤η) (before : |Fprev-Hprev|≤η) :
    |(F-Fprev)-(H-Hprev)|≤2*η := by
  rw [abs_le] at *
  constructor <;> linarith

theorem additive {T : Type*} [DecidableEq T] (x : List (Option T)) (fallback : T)
    (p rounded : T → ℝ) (ε : ℝ) (w : T)
    (rounding : ∀ t, |p t-rounded t|≤ε/4)
    (sampling : ∀ t, |rounded t-((x.count (some t):ℝ)/x.length)|≤ε/4) :
    p w-ε≤p (EmpiricalSelection.validMode x fallback) := by
  let out := EmpiricalSelection.validMode x fallback
  have cmp : ((x.count (some w):ℝ)/x.length)≤(x.count (some out):ℝ)/x.length :=
    div_le_div_of_nonneg_right (by exact_mod_cast EmpiricalSelection.valid_maximizes x fallback w) (by positivity)
  have left := (abs_le.mp (rounding w)).2
  have centre := (abs_le.mp (sampling w)).2
  have right := (abs_le.mp (rounding out)).1
  have other := (abs_le.mp (sampling out)).1
  change p w-ε≤p out
  linarith

theorem relative {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (out : Ω → T) (p : T → ℝ) (w : T) {ε low δ : ℝ}
    (hε : 0≤ε) (lb : low≤p w)
    (additive_bound : 1-δ ≤ μ.real {x | p w-ε*low≤p (out x)}) :
    1-δ ≤ μ.real {x | (1-ε)*p w≤p (out x)} := by
  apply additive_bound.trans (measureReal_mono ?_)
  intro x hx
  change p w-ε*low≤p (out x) at hx
  change (1-ε)*p w≤p (out x)
  linarith only [hx,mul_le_mul_of_nonneg_left lb hε]

theorem exact_from_additive {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (out : Ω → T) (p : T → ℝ) (w : T) {low γ g δ : ℝ}
    (hlo : 0<low) (hlg : 0<γ) (pw : low≤p w) (rel : γ≤g)
    (gap : ∀ t, t≠w → p t≤(1-g)*p w)
    (guarantee : 1-δ≤μ.real {x | p w-low*γ/2≤p (out x)}) :
    1-δ≤μ.real {x | out x=w} := by
  apply guarantee.trans (measureReal_mono ?_)
  intro x hx
  change p w-low*γ/2≤p (out x) at hx
  change out x=w
  by_contra ne
  have loss := gap _ ne
  have h := mul_le_mul pw rel hlg.le (hlo.le.trans pw)
  nlinarith only [hx,loss,h,mul_pos hlo hlg]

end MostLikelyDelaunay.SamplingGuarantees
