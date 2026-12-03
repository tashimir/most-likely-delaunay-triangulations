-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.GridCurves

namespace MostLikelyDelaunay.GenericPosition

open GridCurves

def noThree (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → orient a b c ≠ 0

def noFour (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a ≠ c → a ≠ d →
    b ≠ c → b ≠ d → c ≠ d → incircle a b c d ≠ 0

def general (S : Finset Point) : Prop := noThree S ∧ noFour S

theorem empty : general ∅ := by simp [general,noThree,noFour]

private theorem rotate₃ (a b c : Point) : orient a b c = orient b c a := by unfold orient; ring
private theorem swap₃ (a b c : Point) : orient a b c = -orient a c b := by unfold orient; ring
private theorem rotate₄ (a b c d : Point) : incircle a b c d = -incircle b c d a := by
  unfold incircle
  rw [rotate₃ a c d,rotate₃ a b d,rotate₃ a b c]
  ring
private theorem swap₄ (a b c d : Point) : incircle a b c d = -incircle a b d c := by
  unfold incircle
  rw [swap₃ b c d,swap₃ a c d]
  ring

theorem insert {S : Finset Point} {x : Point} (old : general S)
    (line : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → orient a b x ≠ 0)
    (circle : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, orient a b c ≠ 0 → incircle a b c x ≠ 0) :
    general (Insert.insert x S) := by
  constructor
  · intro a ha b hb c hc ab ac bc
    by_cases hx : a = x
    · subst a
      rw [rotate₃]
      exact line b ((Finset.mem_insert.mp hb).resolve_left ab.symm) c ((Finset.mem_insert.mp hc).resolve_left ac.symm) bc
    have ha' := (Finset.mem_insert.mp ha).resolve_left hx
    by_cases hbx : b = x
    · subst b
      rw [swap₃,neg_ne_zero]
      exact line a ha' c ((Finset.mem_insert.mp hc).resolve_left bc.symm) ac
    have hb' := (Finset.mem_insert.mp hb).resolve_left hbx
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact line a ha' b hb' ab
    · exact old.1 a ha' b hb' c hc' ab ac bc
  · intro a ha b hb c hc d hd ab ac ad bc bd cd
    by_cases hx : a = x
    · subst a
      have hb' := (Finset.mem_insert.mp hb).resolve_left ab.symm
      have hc' := (Finset.mem_insert.mp hc).resolve_left ac.symm
      have hd' := (Finset.mem_insert.mp hd).resolve_left ad.symm
      rw [rotate₄,neg_ne_zero]
      exact circle b hb' c hc' d hd' (old.1 b hb' c hc' d hd' bc bd cd)
    have ha' := (Finset.mem_insert.mp ha).resolve_left hx
    by_cases hbx : b = x
    · subst b
      have hc' := (Finset.mem_insert.mp hc).resolve_left bc.symm
      have hd' := (Finset.mem_insert.mp hd).resolve_left bd.symm
      rw [rotate₄,rotate₄ x,neg_neg]
      exact circle c hc' d hd' a ha' (old.1 c hc' d hd' a ha' cd ac.symm ad.symm)
    have hb' := (Finset.mem_insert.mp hb).resolve_left hbx
    by_cases hcx : c = x
    · subst c
      have hd' := (Finset.mem_insert.mp hd).resolve_left cd.symm
      rw [swap₄,neg_ne_zero]
      exact circle a ha' b hb' d hd' (old.1 a ha' b hb' d hd' ab ad bd)
    have hc' := (Finset.mem_insert.mp hc).resolve_left hcx
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact circle a ha' b hb' c hc' (old.1 a ha' b hb' c hc' ab ac bc)
    · exact old.2 a ha' b hb' c hc' d hd' ab ac ad bc bd cd

end MostLikelyDelaunay.GenericPosition
