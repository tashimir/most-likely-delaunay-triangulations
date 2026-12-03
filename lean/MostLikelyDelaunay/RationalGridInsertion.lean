-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.RationalGrid
import MostLikelyDelaunay.GridCurves

open scoped Finset

namespace MostLikelyDelaunay.RationalGridInsertion

open GridCurves

def Fresh (S : Finset (ℚ × ℚ)) (x : ℚ × ℚ) : Prop :=
  x ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → orient a b x ≠ 0) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, orient a b c ≠ 0 → incircle a b c x ≠ 0

instance (S : Finset (ℚ × ℚ)) (x : ℚ × ℚ) : Decidable (Fresh S x) := by
  unfold Fresh
  infer_instance

private def lineHit (s : Finset Point) (x : Point) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ orient a b x = 0

private def incident (a b c x : Point) : Prop := orient a b c ≠ 0 ∧ incircle a b c x = 0

private def circleHit (s : Finset Point) (x : Point) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, incident a b c x

private theorem flip (a b x : Point) : orient a b x = -orient b a x := by
  unfold orient
  ring

private theorem rotateInc {a b c x : Point} (h : incident a b c x) : incident b c a x := by
  have o : orient b c a = orient a b c := by unfold orient; ring
  have i : incircle b c a x = incircle a b c x := by unfold incircle orient; ring
  exact ⟨o ▸ h.1,i ▸ h.2⟩

private theorem flipInc {a b c x : Point} (h : incident a b c x) : incident b a c x := by
  have i : incircle b a c x = -incircle a b c x := by unfold incircle orient; ring
  exact ⟨by rw [flip b a c,neg_ne_zero]; exact h.1,by rw [i,h.2,neg_zero]⟩

private theorem noRepeat {a b c x : Point} (h : incident a b c x) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  obtain ⟨hn,_⟩ := h
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> apply hn <;> unfold orient <;> ring

private theorem pair_only {a b x : Point} (h : lineHit {a,b} x) : orient a b x = 0 := by
  obtain ⟨u,hu,v,hv,ne,h⟩ := h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with hu | hu <;> subst u <;> rcases hv with hv | hv <;> subst v
  all_goals first | contradiction | exact h | rw [flip a b x,h,neg_zero]

private theorem triple_only {a b c x : Point} (h : circleHit {a,b,c} x) : incident a b c x := by
  obtain ⟨u,hu,v,hv,w,hw,h⟩ := h
  obtain ⟨uv,vw,uw⟩ := noRepeat h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv hw
  rcases hu with hu | hu | hu <;> subst u <;>
    rcases hv with hv | hv | hv <;> subst v <;>
    rcases hw with hw | hw | hw <;> subst w
  all_goals first | contradiction | exact h | exact rotateInc h | exact rotateInc (rotateInc h) |
    exact flipInc h | exact rotateInc (flipInc h) | exact rotateInc (rotateInc (flipInc h))

theorem exists_geometric (S : Finset (ℚ × ℚ)) (X Y : Finset ℚ) (n k : ℕ) (hS : S.card ≤ n)
    (size : k=n^3+1) (hx : X.card=k) (hy : Y.card=k) : ∃ x ∈ X ×ˢ Y, Fresh S x := by
  classical
  let grid := X ×ˢ Y
  let lines (s : Finset Point) := grid.filter (lineHit s)
  let circles (s : Finset Point) := grid.filter (circleHit s)
  have lineBound (s) (hs : s ∈ S.powersetCard 2) : (lines s).card ≤ k := by
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    apply (Finset.card_le_card (t := grid.filter (fun x => orient a b x = 0)) ?_).trans (pair_card X Y hx hy a b ne)
    intro x h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,pair_only (Finset.mem_filter.mp h).2⟩
  have circleBound (s) (hs : s ∈ S.powersetCard 3) : (circles s).card ≤ 2*k := by
    obtain ⟨a,b,c,_,_,_,rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hs).2
    by_cases col : orient a b c = 0
    · have no : circles {a,b,c} = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro x h
        exact (triple_only (Finset.mem_filter.mp h).2).1 col)
      simp [no]
    · apply (Finset.card_le_card (t := grid.filter (fun x => incircle a b c x = 0)) ?_).trans (triple_card X Y hx a b c col)
      intro x h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(triple_only (Finset.mem_filter.mp h).2).2⟩
  obtain ⟨x,hxg,fresh,pairs,triples⟩ := RationalGrid.exists_avoiding S grid n k hS size
    (by simp [grid,hx,hy]) lines circles lineBound circleBound
  refine ⟨x,hxg,fresh,?_,?_⟩
  · intro a ha b hb ne z
    have within : ({a,b} : Finset Point) ⊆ S := by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    have card2 : ({a,b} : Finset Point).card = 2 := Finset.card_eq_two.mpr ⟨_,_,ne,rfl⟩
    apply pairs {a,b} (Finset.mem_powersetCard.mpr ⟨within,card2⟩)
    exact Finset.mem_filter.mpr ⟨hxg,a,by simp,b,by simp,ne,z⟩
  · intro a ha b hb c hc hn z
    have within : ({a,b,c} : Finset Point) ⊆ S := by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    obtain ⟨ab,bc,ac⟩ := noRepeat (show incident a b c x from ⟨hn,z⟩)
    have card3 : ({a,b,c} : Finset Point).card = 3 := Finset.card_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩
    apply triples {a,b,c} (Finset.mem_powersetCard.mpr ⟨within,card3⟩)
    exact Finset.mem_filter.mpr ⟨hxg,a,by simp,b,by simp,c,by simp,hn,z⟩

end MostLikelyDelaunay.RationalGridInsertion
