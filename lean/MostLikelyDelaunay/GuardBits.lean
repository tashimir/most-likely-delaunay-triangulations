-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GuardedCompletion
import MostLikelyDelaunay.RationalClearanceGridBits

namespace MostLikelyDelaunay.GuardBits

open GridCurves RationalClearance RationalClearanceBits GuardTriangle GuardInsertion

def indices (ps : List Point) := ((ps.toFinset.card+2)^3+2).log2+1

private theorem one : bounded 1 0 := by unfold bounded; decide

private theorem abs_bound {q : ℚ} {B : ℕ} (hq : bounded q B) : bounded |q| B := by
  rcases le_total 0 q with h | h
  · rwa [abs_of_nonneg h]
  · simpa only [abs_of_nonpos h,bounded,height,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,Int.natAbs_neg] using hq

theorem width_bound (S : Finset Point) {B : ℕ} (all : ∀ x ∈ S, pointBound x B) :
    bounded (halfWidth S+1) (B+2) := by
  let f := fun x : Point => max |x.1| |x.2|
  let S' := insert ((0,0):Point) S
  have hn : S'.Nonempty := Finset.insert_nonempty ..
  have cap : bounded (S'.sup' hn f) B := by
    obtain ⟨u,hu,eq⟩ := Finset.exists_mem_eq_sup' hn f
    rw [eq]
    rcases Finset.mem_insert.mp hu with rfl | h
    · change height (max |(0:ℚ)| |0|)≤2^B
      simp only [abs_zero,max_self]
      exact Nat.one_le_pow B 2 (by decide)
    · dsimp only [f]
      rcases max_choice |u.1| |u.2| with eq | eq
      · rw [eq]
        exact abs_bound (all u h).1
      · rw [eq]
        exact abs_bound (all u h).2
  have result := plus (plus cap one) one
  change bounded (S'.sup' hn f+1+1) (B+2)
  simpa only [Nat.add_zero] using result

private theorem pick_bound (S : Finset Point) (H : ℚ) (c : Corner) {W K : ℕ}
    (hw : bounded (H+1) W) (wk : GenericPlacement.width S+1≤2^K) :
    pointBound (pick S H c) (2*W+8+2*K) := by
  let m : Point := (((lower H c).1+(upper H c).1)/2,((lower H c).2+(upper H c).2)/2)
  have coord (a : ℚ) (ah : bounded a 4) : bounded (a*(H+1)/2) (W+5) := by
    have bd := divide (times_bound ah hw) (show bounded 2 1 by unfold bounded; decide)
    simpa only [show 4+W+1=W+5 by omega] using bd
  have hm : pointBound m (W+5) := by
    cases c
    · constructor
      · convert coord (-11) (by unfold bounded; decide) using 1
        dsimp [m,lower,upper]
        ring
      · convert coord (-7) (by unfold bounded; decide) using 1
        dsimp [m,lower,upper]
        ring
    · constructor
      · convert coord 11 (by unfold bounded; decide) using 1
        dsimp [m,lower,upper]
        ring
      · convert coord (-7) (by unfold bounded; decide) using 1
        dsimp [m,lower,upper]
        ring
    · constructor
      · convert coord 0 (by unfold bounded; decide) using 1
        dsimp [m,lower,upper]
        ring
      · convert coord 13 (by unfold bounded; decide) using 1
        dsimp [m,lower,upper]
        ring
  have hr := divide hw (show bounded 4 2 by unfold bounded; decide)
  have picked := RationalClearanceGridBits.selected_bound S hm hr wk
  change pointBound (GenericPlacement.select S m ((H+1)/4)) _
  simpa only [show W+5+(W+2)+2*K+1=2*W+8+2*K by omega] using picked

theorem guarded_bound (ps cs : List Point) {B : ℕ} (sites : ∀ p∈ps, pointBound p B)
    (centres : ∀ p∈cs, pointBound p B) :
    ∀ x∈GuardedCompletion.guarded ps cs, pointBound x (2*B+12+2*indices ps) := by
  let S := ps.toFinset
  let H := halfWidth (S ∪ cs.toFinset)
  let a := pick S H .left
  let b := pick (insert a S) H .right
  let z := pick (insert b (insert a S)) H .top
  have wh : bounded (H+1) (B+2) := width_bound _ (by
    intro p hp
    rcases Finset.mem_union.mp hp with old | cell
    · exact sites p (List.mem_toFinset.mp old)
    · exact centres p (List.mem_toFinset.mp cell))
  have picked (T : Finset Point) (c : Corner) (hT : T.card≤S.card+2) :
      pointBound (pick T H c) (2*B+12+2*indices ps) := by
    have wk : GenericPlacement.width T + 1≤2^indices ps := by
      apply le_trans _ Nat.lt_log2_self.le
      change T.card^3+1+1≤(S.card+2)^3+2
      have pw := Nat.pow_le_pow_left hT 3
      omega
    simpa only [show 2*(B+2)+8+2*indices ps=2*B+12+2*indices ps by omega]
      using pick_bound T H c wh wk
  have count := Finset.card_insert_le a S
  have count' := Finset.card_insert_le b (insert a S)
  intro x mem
  change x∈ps++[a,b,z] at mem
  rcases List.mem_append.mp mem with old | guards
  · have h := sites x old
    have enlarge : (2:ℕ)^B≤2^(2*B+12+2*indices ps) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨h.1.trans enlarge,h.2.trans enlarge⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at guards
    rcases guards with rfl | rfl | rfl
    · exact picked S .left (by omega)
    · exact picked _ .right (by omega)
    · exact picked _ .top (by omega)

end MostLikelyDelaunay.GuardBits
