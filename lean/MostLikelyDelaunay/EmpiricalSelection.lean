-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.HistogramRecovery

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.EmpiricalSelection

variable {T : Type*} [DecidableEq T]

def choose (score : T → ℕ) (current : T) : List T → T
  | [] => current
  | x::xs => choose score (if score current < score x then x else current) xs

omit [DecidableEq T] in
theorem choose_spec (score : T → ℕ) (c : T) (l : List T) :
    score c≤score (choose score c l) ∧ ∀ t∈l, score t≤score (choose score c l) := by
  induction l generalizing c with
  | nil => simp [choose]
  | cons x xs ih =>
    let b := if score c<score x then x else c
    have curr : score c≤score b := by dsimp [b]; split <;> omega
    have head : score x≤score b := by dsimp [b]; split <;> omega
    have h := ih b
    change score c≤score (choose score b xs) ∧ _
    refine ⟨curr.trans h.1,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with eq | rest
    · subst t; exact head.trans h.1
    · exact h.2 t rest

def mode {n : ℕ} (x : Fin n → T) (fallback : T) :=
  choose (HistogramBound.count x) fallback (List.ofFn x)

theorem maximizes {n : ℕ} (x : Fin n → T) (fallback t : T) :
    HistogramBound.count x t≤HistogramBound.count x (mode x fallback) := by
  by_cases seen : t∈List.ofFn x
  · exact (choose_spec _ _ _).2 _ seen
  · have all (i : Fin n) : x i≠t := fun eq => seen (List.mem_ofFn.mpr ⟨i,eq⟩)
    simp [HistogramBound.count,all]

def validMode (x : List (Option T)) (fallback : T) :=
  choose (fun t => x.count (some t)) fallback (x.filterMap id)

theorem valid_maximizes (x : List (Option T)) (fallback t : T) :
    x.count (some t)≤x.count (some (validMode x fallback)) := by
  by_cases h : some t∈x
  · exact (choose_spec (fun y : T => x.count (some y)) fallback (x.filterMap id)).2 t
      (List.mem_filterMap.mpr ⟨some t,h,rfl⟩)
  · simp [List.count_eq_zero.mpr h]

theorem samples_return_mode {Ω : Type*} [MeasurableSpace Ω] [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Fin n → Ω → T) (hm : ∀ i, Measurable (f i)) (ind : iIndepFun f μ)
    (p : T → ℝ) (law : ∀ i t, μ.real (f i ⁻¹' {t})=p t)
    (pos : ∀ t, 0≤p t) (total : ∑ t, p t=1) (w fallback : T) {g δ : ℝ}
    (pw : 0<p w) (hg : 0<g) (hd : 0<δ) (hd' : δ≤1)
    (gap : ∀ t, t≠w → p t≤(1-g)*p w)
    (size : 20/(p w*g^2)*Real.log (2*Fintype.card T/δ) ≤ n) :
    1-δ ≤ μ.real {ω | mode (fun i => f i ω) fallback=w} := by
  have ideal := HistogramRecovery.empirical_mode_recovery μ f hm ind p law pos total w pw hg hd hd' gap size
  apply ideal.trans (measureReal_mono ?_)
  intro ω h
  change mode (fun i => f i ω) fallback=w
  by_contra ne
  exact (not_lt_of_ge (maximizes (fun i => f i ω) fallback w)) (h _ ne)

end MostLikelyDelaunay.EmpiricalSelection
