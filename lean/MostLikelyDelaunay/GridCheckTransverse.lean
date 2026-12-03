-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDrawingCheck

namespace MostLikelyDelaunay.GridDrawingCheck
open GridCurves PlaneLayoutGrid

def EndsOnly (a b c d : Point) := ∀ s t : ℚ,0≤s → s≤1 → 0≤t → t≤1 →
  interp a b s=interp c d t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)

private theorem crossing_param (a b : ℚ) (ne : b-a≠0) (h : ¬strictSide a b) :
    0≤-a/(b-a) ∧ -a/(b-a)≤1 := by
  rcases lt_or_gt_of_ne ne with neg|pos
  · have p : 0≤a := by by_contra! ha; exact h (.inr ⟨ha,by linarith⟩)
    have q : b≤0 := by by_contra! hb; exact h (.inl ⟨by linarith,hb⟩)
    exact ⟨(le_div_iff_of_neg neg).2 (by linarith),
      (div_le_iff_of_neg neg).2 (by linarith)⟩
  · have p : a≤0 := by by_contra! ha; exact h (.inl ⟨ha,by linarith⟩)
    have q : 0≤b := by by_contra! hb; exact h (.inr ⟨by linarith,hb⟩)
    exact ⟨div_nonneg (by linarith) pos.le,(div_le_iff₀ pos).2 (by linarith)⟩

private theorem weak_end (a b : ℚ) (ne : b-a≠0)
    (endpoint : -a/(b-a)=0 ∨ -a/(b-a)=1) : weakSide a b := by
  have h : a=0 ∨ b=0 := by
    rcases endpoint with h|h
    · exact .inl (by have := (div_eq_zero_iff.mp h).resolve_right ne; linarith)
    · exact .inr (by have := (div_eq_one_iff_eq ne).mp h; linarith)
  rcases h with rfl|rfl <;> unfold weakSide <;> rcases lt_or_gt_of_ne ne with lt|gt <;> grind

theorem transverse {a b c d : Point} (ne : orient a b d-orient a b c≠0)
    (ends : EndsOnly a b c d) : Good a b c d := by
  by_cases u : strictSide (orient a b c) (orient a b d)
  · exact .inl u
  by_cases v : strictSide (orient c d a) (orient c d b)
  · exact .inr (.inl v)
  have opposite : orient c d b-orient c d a = -(orient a b d-orient a b c) := by unfold orient; ring
  have nz : orient c d b-orient c d a≠0 := by rw [opposite]; exact neg_ne_zero.mpr ne
  obtain ⟨ts,te⟩ := crossing_param _ _ ne u
  obtain ⟨ss,se⟩ := crossing_param _ _ nz v
  have eq : interp a b (-orient c d a/(orient c d b-orient c d a))=
      interp c d (-orient a b c/(orient a b d-orient a b c)) := by
    rw [opposite]
    apply Prod.ext <;> dsimp only [interp,mix] <;> field_simp [ne] <;> unfold orient <;> ring
  obtain ⟨s,t⟩ := ends _ _ ss se ts te eq
  exact .inr (.inr (.inl ⟨weak_end _ _ ne t,weak_end _ _ nz s⟩))

end MostLikelyDelaunay.GridDrawingCheck
