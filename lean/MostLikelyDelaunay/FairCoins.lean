-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

namespace MostLikelyDelaunay.FairCoins

abbrev Tape (n : ℕ) := Fin n → Bool

noncomputable def count {n : ℕ} (event : Tape n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter event).card

def TwoThirds {n : ℕ} (event : Tape n → Prop) : Prop := 2*2^n ≤ 3*count event

theorem tapes (n : ℕ) : Fintype.card (Tape n)=2^n := by
  simp [Tape,Fintype.card_pi]

theorem count_mono {n : ℕ} {event larger : Tape n → Prop} (h : ∀ t, event t → larger t) :
    count event ≤ count larger := by
  classical
  apply Finset.card_le_card
  intro t ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h _ (Finset.mem_filter.mp ht).2⟩

theorem TwoThirds.mono {n : ℕ} {event larger : Tape n → Prop} (s : TwoThirds event)
    (h : ∀ t,event t → larger t) : TwoThirds larger :=
  s.trans (Nat.mul_le_mul_left _ (count_mono h))

theorem TwoThirds.exists_tape {n : ℕ} {event : Tape n → Prop} (s : TwoThirds event) : ∃ t,event t := by
  classical
  by_contra! empty
  have z : count event=0 := by simp [count,empty]
  have pos : 0<(2:ℕ)^n := Nat.pow_pos (by decide)
  unfold TwoThirds at s
  omega

theorem twoThirds_iff_probability {n : ℕ} (event : Tape n → Prop) :
    TwoThirds event ↔ (2:ℚ)/3 ≤ (count event:ℚ)/(2:ℚ)^n := by
  rw [div_le_div_iff₀ (by norm_num : (0:ℚ)<3) (by positivity)]
  unfold TwoThirds
  rw [mul_comm (count event:ℚ)]
  exact_mod_cast Iff.rfl

end MostLikelyDelaunay.FairCoins
