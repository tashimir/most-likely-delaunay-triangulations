-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCheckTransverse

namespace MostLikelyDelaunay.GridDrawingCheck
open GridCurves PlaneLayoutGrid

private theorem between {a b z : ℚ} (h : min a b<z) (k : z<max a b) :
    ∃ s : ℚ, 0<s ∧ s<1 ∧ mix a b s=z := by
  rcases le_total a b with ab|ba
  · rw [min_eq_left ab] at h; rw [max_eq_right ab] at k
    have pos : 0<b-a := by linarith
    refine ⟨(z-a)/(b-a),div_pos (by linarith) pos,(div_lt_one pos).2 (by linarith),?_⟩
    unfold mix; rw [div_mul_cancel₀ _ (ne_of_gt pos)]
    ring
  · rw [min_eq_right ba] at h; rw [max_eq_left ba] at k
    have neg : b-a<0 := by linarith
    refine ⟨(z-a)/(b-a),div_pos_of_neg_of_neg (by linarith) neg,(div_lt_iff_of_neg neg).2 (by linarith),?_⟩
    unfold mix; rw [div_mul_cancel₀ _ (ne_of_lt neg)]
    ring

private theorem overlap {a b c d : ℚ} (ab : a≠b) (cd : c≠d) (bad : ¬axisGap a b c d) :
    ∃ s t : ℚ, 0<s ∧ s<1 ∧ 0<t ∧ t<1 ∧ mix a b s=mix c d t := by
  have hi : max (min a b) (min c d) < min (max a b) (max c d) := by
    unfold axisGap at bad
    rcases lt_or_gt_of_ne ab with p|p <;> rcases lt_or_gt_of_ne cd with q|q <;>
      simp [p.le,q.le,max_lt_iff,lt_min_iff] <;> grind
  let z := (max (min a b) (min c d) + min (max a b) (max c d))/2
  have lo : max (min a b) (min c d)<z := by dsimp [z]; linarith
  have up : z<min (max a b) (max c d) := by dsimp [z]; linarith
  obtain ⟨s,sp,sq,es⟩ := between ((le_max_left _ _).trans_lt lo) (up.trans_le (min_le_left _ _))
  obtain ⟨t,tp,tq,et⟩ := between ((le_max_right _ _).trans_lt lo) (up.trans_le (min_le_right _ _))
  exact ⟨s,t,sp,sq,tp,tq,es.trans et.symm⟩

private theorem on_common {a b c d : Point} (hc : orient a b c=0) (hd : orient a b d=0) (s t : ℚ) :
    (b.1-a.1)*((interp a b s).2-(interp c d t).2)=
    (b.2-a.2)*((interp a b s).1-(interp c d t).1) := by
  unfold orient at hc hd
  dsimp [interp,mix]
  linear_combination (t-1)*hc - t*hd

theorem collinear {a b c d : Point} (ab : a≠b) (cd : c≠d)
    (hc : orient a b c=0) (hd : orient a b d=0) (ends : EndsOnly a b c d) : Good a b c d := by
  have det := on_common hc hd
  have slope : (b.1-a.1)*(d.2-c.2)=(b.2-a.2)*(d.1-c.1) := by
    unfold orient at hc hd
    linear_combination hd-hc
  by_cases ax : a.1=b.1
  · have ay : a.2≠b.2 := fun e => ab (Prod.ext ax e)
    have cy : c.2≠d.2 := by
      intro e; apply cd; apply Prod.ext _ e
      rw [ax,sub_self,zero_mul] at slope
      rcases mul_eq_zero.mp slope.symm with h|h
      · exact False.elim (ay (by linarith))
      · linarith
    by_cases g : axisGap a.2 b.2 c.2 d.2
    · exact .inr (.inr (.inr (.inr g)))
    obtain ⟨s,t,sp,sq,tp,tq,e⟩ := overlap ay cy g
    have det' := det s t
    change (interp a b s).2=(interp c d t).2 at e
    rw [e,sub_self,mul_zero] at det'
    rcases mul_eq_zero.mp det'.symm with h|h
    · exact False.elim (ay (by linarith))
    have eq := Prod.ext (sub_eq_zero.mp h) e
    rcases (ends _ _ sp.le sq.le tp.le tq.le eq).1 with h|h <;> linarith
  · have cx : c.1≠d.1 := by
      intro e; apply cd; apply Prod.ext e
      rw [e,sub_self,mul_zero] at slope
      rcases mul_eq_zero.mp slope with h|h
      · exact False.elim (ax (by linarith))
      · linarith
    by_cases g : axisGap a.1 b.1 c.1 d.1
    · exact .inr (.inr (.inr (.inl g)))
    obtain ⟨s,t,sp,sq,tp,tq,e⟩ := overlap ax cx g
    have det' := det s t
    change (interp a b s).1=(interp c d t).1 at e
    rw [e,sub_self,mul_zero] at det'
    rcases mul_eq_zero.mp det' with h|h
    · exact False.elim (ax (by linarith))
    have eq := Prod.ext e (sub_eq_zero.mp h)
    rcases (ends _ _ sp.le sq.le tp.le tq.le eq).1 with h|h <;> linarith

theorem good_iff {a b c d : Point} (ab : a≠b) (cd : c≠d) : Good a b c d ↔ EndsOnly a b c d := by
  refine ⟨fun h _ _ a b c d => separated h a b c d,?_⟩
  intro h
  by_cases diff : orient a b d-orient a b c=0
  · by_cases zero : orient a b c=0
    · exact collinear ab cd zero (by linarith) h
    · refine .inl ?_
      rcases lt_or_gt_of_ne zero with lt|gt
      · exact .inr ⟨lt,by linarith⟩
      · exact .inl ⟨gt,by linarith⟩
  · exact transverse diff h

end MostLikelyDelaunay.GridDrawingCheck
