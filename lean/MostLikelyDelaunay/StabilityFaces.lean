-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.LocalFaces
import MostLikelyDelaunay.StabilityBounds

namespace MostLikelyDelaunay.StabilityFaces
open IncirclePolynomial LocalFaces StabilityBounds

abbrev Sites (L : Type*) := L → Point
noncomputable abbrev area (p : Sites L) (a b c : L) := orient (p a) (p b) (p c)
noncomputable abbrev test (p : Sites L) (a b c j : L) := incircle (p a) (p b) (p c) (p j)
def EmptyAt (p : Sites L) (a b c : L) : Prop := ∀ j,area p a b c*test p a b c j≤0
def NoCollinear (p : Sites L) : Prop := ∀ a b c,a≠b → a≠c → b≠c → area p a b c≠0

structure Preserves (p q : Sites L) : Prop where
  orient : ∀ a b c,area p a b c≠0 → sameSign (area p a b c) (area q a b c)
  incircle : ∀ a b c j,test p a b c j≠0 → sameSign (test p a b c j) (test q a b c j)

def Opposed (p : Sites L) : Prop := ∀ a b c,a≠b → a≠c → b≠c → area p a b c=0 →
  ∃ j k,test p a b c j<0 ∧ 0<test p a b c k

private theorem multiplied {a b x y : ℝ} (u : sameSign a b) (v : sameSign x y) :
    a*x≤0 ↔ b*y≤0 := by
  rw [←not_lt,←not_lt,mul_pos_iff,mul_pos_iff,u.1,u.2,v.1,v.2]

private theorem equal_signs {a x y : ℝ} (h : sameSign a x) (g : sameSign a y) : sameSign x y :=
  ⟨h.1.symm.trans g.1,h.2.symm.trans g.2⟩

theorem triangle_iff [Fintype L] [DecidableEq L] (p : Sites L) {a b c : L} (ok : area p a b c≠0) :
    {a,b,c} ∈ labelledTriangles p Finset.univ ↔ EmptyAt p a b c := by
  rw [mem_triangle p Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) ok]
  have sign := mul_self_pos.mpr ok
  constructor
  · intro h j
    exact (outside_iff _ _ _ _ sign).1 (h.2.2.2.2 _ ⟨j,by simp,rfl⟩)
  · intro h
    refine ⟨⟨a,by simp,rfl⟩,⟨b,by simp,rfl⟩,⟨c,by simp,rfl⟩,ok,?_⟩
    rintro _ ⟨j,_,rfl⟩
    exact (outside_iff _ _ _ _ sign).2 (h j)

private theorem blocks_flat {p q : Sites L} (keep : Preserves p q) (flat : Opposed p)
    {a b c : L} (ab : a≠b) (ac : a≠c) (bc : b≠c) (z : area p a b c=0) (nz : area q a b c≠0) :
    ¬ EmptyAt q a b c := by
  obtain ⟨j,k,neg,pos⟩:=flat a b c ab ac bc z
  intro h
  rcases lt_or_gt_of_ne nz with down|up
  · exact (mul_pos_of_neg_of_neg down ((keep.incircle a b c j neg.ne).2.mp neg)).not_ge (h j)
  · exact (mul_pos up ((keep.incircle a b c k pos.ne').1.mp pos)).not_ge (h k)

theorem fixed_faces [Fintype L] [DecidableEq L] (p q r : Sites L)
    (flat : Opposed p) (hq : Preserves p q) (hr : Preserves p r) (gq : NoCollinear q) (gr : NoCollinear r)
    (cells : ∀ a b c j,a≠b → a≠c → b≠c → area p a b c≠0 → EmptyAt p a b c →
      test p a b c j=0 → sameSign (test q a b c j) (test r a b c j)) :
    labelledTriangles q Finset.univ=labelledTriangles r Finset.univ := by
  classical
  ext F
  have shape (x : Sites L) (h : F∈labelledTriangles x Finset.univ) : F.card=3 :=
    (Finset.mem_filter.mp h).2.1
  by_cases three : F.card=3
  · obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=Finset.card_eq_three.mp three
    have qn:=gq a b c ab ac bc
    have rn:=gr a b c ab ac bc
    rw [triangle_iff q qn,triangle_iff r rn]
    by_cases z : area p a b c=0
    · exact iff_of_false (blocks_flat hq flat ab ac bc z qn) (blocks_flat hr flat ab ac bc z rn)
    have oq:=hq.orient a b c z
    have orr:=hr.orient a b c z
    by_cases empty : EmptyAt p a b c
    · apply forall_congr'
      intro j
      apply multiplied (equal_signs oq orr)
      by_cases t : test p a b c j=0
      · exact cells a b c j ab ac bc z empty t
      · exact equal_signs (hq.incircle a b c j t) (hr.incircle a b c j t)
    · unfold EmptyAt at empty
      push Not at empty
      obtain ⟨j,pos⟩:=empty
      have t : test p a b c j≠0 := by intro eq; rw [eq,mul_zero] at pos; exact pos.false
      apply iff_of_false
      · exact fun e => pos.not_ge ((multiplied oq (hq.incircle a b c j t)).2 (e j))
      · exact fun e => pos.not_ge ((multiplied orr (hr.incircle a b c j t)).2 (e j))
  · exact iff_of_false (fun h => three (shape q h)) (fun h => three (shape r h))

end MostLikelyDelaunay.StabilityFaces
