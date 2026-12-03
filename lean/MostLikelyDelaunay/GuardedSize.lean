-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.CompletionSize
import MostLikelyDelaunay.GuardBits

namespace MostLikelyDelaunay.GuardedSize

open GridCurves RationalClearanceBits

private theorem log_mono {u v : ℕ} (pos : u ≠ 0) (le : u ≤ v) : u.log2 ≤ v.log2 :=
  (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le pos).trans le)

private theorem budget_mono (B m : ℕ) {n N : ℕ} (size : n ≤ N) :
    CompletionSize.budget B n m ≤ CompletionSize.budget B N m := by
  have first : ((n+m^2)^3+2).log2 ≤ ((N+m^2)^3+2).log2 :=
    log_mono (by omega) (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right size _) 3) _)
  have cmp := Nat.add_le_add size (Nat.choose_le_choose 3 size)
  have last : ((n+n.choose 3)^3+2).log2 ≤ ((N+N.choose 3)^3+2).log2 :=
    log_mono (by omega) (Nat.add_le_add_right (Nat.pow_le_pow_left cmp 3) _)
  dsimp only [CompletionSize.budget,CompletionSize.gridBits]
  omega

theorem coordinates (ps cs : List Point) {B : ℕ}
    (sites : ∀ x∈ps, pointBound x B) (centres : ∀ c∈cs, pointBound c B) :
    let P := 2*B+12+2*GuardBits.indices ps
    let K := CompletionSize.budget P (ps.toFinset.card+3) cs.toFinset.card
    ∀ x∈GuardedCompletion.run ps cs, pointBound x K := by
  intro P K x hx
  have cb (c) (hc : c ∈ cs) : pointBound c P := by
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show B ≤ P by dsimp [P]; omega)
    exact ⟨(centres c hc).1.trans le,(centres c hc).2.trans le⟩
  have hb := CompletionSize.all_coordinates (GuardedCompletion.guarded ps cs) cs
    (GuardBits.guarded_bound ps cs sites centres) cb x hx
  let g := GuardedCompletion.guards ps cs
  have card : (GuardedCompletion.guarded ps cs).toFinset.card ≤ ps.toFinset.card+3 := by
    change (ps ++ [g.left,g.right,g.top]).toFinset.card ≤ _
    rw [List.toFinset_append]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add_left
      (List.toFinset_card_le (l:=[g.left,g.right,g.top])) _)
  have le := Nat.pow_le_pow_right (by decide : 0<2) (budget_mono P cs.toFinset.card card)
  exact ⟨hb.1.trans le,hb.2.trans le⟩

end MostLikelyDelaunay.GuardedSize
