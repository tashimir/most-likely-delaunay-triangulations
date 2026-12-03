-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.ConstantBlock

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.LinearDecoding

open CellTests BlockLaw Pattern CycleMarginals ConstantDecoding

variable {V E : Type*} {C : V → Type*} [DecidableEq V] [Fintype V]

def selected (d : ∀ v, C v) (s : Sigma C ⊕ E → Bool) : Finset V :=
  Finset.univ.filter fun v => s (.inl ⟨v,d v⟩) = true

def aligned (d : ∀ v, C v) (s : Sigma C ⊕ E → Bool) : Prop :=
  ∀ v q, s (.inl ⟨v,q⟩) = s (.inl ⟨v,d v⟩)

def correct (G : SimpleGraph V) (d : ∀ v, C v) (s : Sigma C ⊕ E → Bool) : Prop :=
  aligned d s ∧ Score.MaximumIndependent G (selected d s)

omit [DecidableEq V] in
theorem exists_maximum (G : SimpleGraph V) : ∃ T, Score.MaximumIndependent G T := by
  classical
  obtain ⟨T, _, hT⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (Score.score G (1/2)) Finset.univ_nonempty
  exact ⟨T, (Score.maximizes_iff G (by norm_num : (1:ℝ)/5 ≤ 1/2)
    (by norm_num) T).mp (fun S => hT S (Finset.mem_univ _))⟩

theorem choice_of_aligned (d : ∀ v, C v) {s : Sigma C ⊕ E → Bool} (hs : aligned d s) :
    ConstantBlock.choice (selected d s) (fun e => s (.inr e)) = s := by
  funext i
  cases i with
  | inr e => rfl
  | inl q =>
    rw [hs q.1 q.2]
    simp [ConstantBlock.choice,phase,selected]

omit [Fintype V] [DecidableEq V] in
theorem mixed_of_not_aligned (d : ∀ v, C v) {s : Sigma C ⊕ E → Bool} (hs : ¬ aligned d s) :
    ∃ v, (∃ q : C v, s (.inl ⟨v,q⟩) = true) ∧ (∃ q : C v, s (.inl ⟨v,q⟩) = false) := by
  unfold aligned at hs
  push Not at hs
  obtain ⟨v,q,hq⟩ := hs
  cases h : s (.inl ⟨v,d v⟩) <;> cases h' : s (.inl ⟨v,q⟩) <;> simp_all
  · exact ⟨v,⟨q,h'⟩,⟨d v,h⟩⟩
  · exact ⟨v,⟨d v,h⟩,⟨q,h'⟩⟩

theorem margins {X : Type*} (p : X → ℝ) (good : X → Prop) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (cap : ∀ x, (2:ℝ)^n*p x ≤ 2)
    (improves : ∀ x, ¬ good x → ∃ y, (2:ℝ)^n*p x + 2*δ ≤ (2:ℝ)^n*p y)
    (mode : X) (hmode : ∀ y, p y ≤ p mode) :
    good mode ∧ ∀ x, ¬ good x → p x ≤ p mode - 2*δ/2^n ∧ p x ≤ (1-δ)*p mode := by
  have hpow : 0 < (2:ℝ)^n := by positivity
  have compare x (hx : ¬ good x) : (2:ℝ)^n*p x + 2*δ ≤ (2:ℝ)^n*p mode := by
    obtain ⟨y,hy⟩ := improves x hx
    exact hy.trans (mul_le_mul_of_nonneg_left (hmode y) hpow.le)
  constructor
  · by_contra hn
    linarith [compare mode hn]
  · intro x hx
    have gap := compare x hx
    constructor
    · have hdiff : 2*δ/(2:ℝ)^n ≤ p mode-p x :=
        (div_le_iff₀ hpow).mpr (by linarith only [gap])
      linarith
    · have hscaled := mul_le_mul_of_nonneg_left (cap mode) hδ.le
      apply (le_of_mul_le_mul_left ?_ hpow : p x ≤ (1-δ)*p mode)
      linarith only [gap,hscaled]

theorem improvements (G : SimpleGraph V) (d : ∀ v, C v)
    (p : (Sigma C ⊕ E → Bool) → ℝ) {margin : ℝ}
    (mixed : ∀ s v, (∃ q : C v, s (.inl ⟨v,q⟩) = true) →
      (∃ q : C v, s (.inl ⟨v,q⟩) = false) → ∃ s', p s + margin ≤ p s')
    (fixedPhases : ∀ T S, Score.MaximumIndependent G T → ¬ Score.MaximumIndependent G S →
      ∀ x : E → Bool, ∃ y : E → Bool, p (ConstantBlock.choice S x) + margin ≤ p (ConstantBlock.choice T y)) :
    ∀ s, ¬ correct G d s → ∃ s', p s + margin ≤ p s' := by
  intro s bad
  by_cases ha : aligned d s
  · obtain ⟨T,hT⟩ := exists_maximum G
    have hS : ¬Score.MaximumIndependent G (selected d s) := fun h => bad ⟨ha,h⟩
    obtain ⟨y,hy⟩ := fixedPhases T (selected d s) hT hS (fun e => s (.inr e))
    rw [choice_of_aligned d ha] at hy
    exact ⟨_,hy⟩
  · obtain ⟨v,ht,hf⟩ := mixed_of_not_aligned d ha
    exact mixed s v ht hf

end MostLikelyDelaunay.LinearDecoding
