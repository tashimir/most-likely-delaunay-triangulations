-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.SliceGeometry
import MostLikelyDelaunay.SlicePerm

namespace MostLikelyDelaunay.SliceCover
open SliceIndices SlicePerm SliceGeometry QuantileSigns IncirclePolynomial
open QuantilePlane

theorem first {n : ℕ} (p : Fin n→Point) (t : Fin n) (o d : Point) (u v : ℝ)
    (h : ∀ i, sign ((predicates (slice p t o d) i).eval u)=sign ((predicates (slice p t o d) i).eval v)) :
    let f := positions p t o d u
    let g := positions p t o d v
    (∀ a b,O f g t a b) ∧ (∀ a b c,I f g t a b c) := by
  let f := positions p t o d u
  let g := positions p t o d v
  constructor
  · intro a b
    by_cases ta : t=a; · exact Odup f g _ _ _ (.inl ta)
    by_cases tb : t=b; · exact Odup f g _ _ _ (.inr (.inl tb))
    by_cases ab : a=b; · exact Odup f g _ _ _ (.inr (.inr ab))
    obtain ⟨i,hi⟩ := hit t {a,b} 2 (by simp [ta,tb]) (by simp [ab])
    obtain ⟨_,e⟩ := pair_spec t i
    let x := (pair t i).1
    let y := (pair t i).2
    have xy : O f g t x y := by
      have w:=h (.inl i)
      rw [pair_eval p t o d u i, pair_eval p t o d v i] at w
      exact w
    rcases pair_cases ab (hi.symm.trans e) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact xy
    · exact (O2 f g t x y).1 xy
  · intro a b c
    by_cases ta : t=a; · exact Idup f g _ _ _ _ (by tauto)
    by_cases tb : t=b; · exact Idup f g _ _ _ _ (by tauto)
    by_cases tc : t=c; · exact Idup f g _ _ _ _ (by tauto)
    by_cases ab : a=b; · exact Idup f g _ _ _ _ (by tauto)
    by_cases ac : a=c; · exact Idup f g _ _ _ _ (by tauto)
    by_cases bc : b=c; · exact Idup f g _ _ _ _ (by tauto)
    obtain ⟨i,hi⟩ := hit t {a,b,c} 3 (by simp [ta,tb,tc]) (by simp [ab,ac,bc])
    obtain ⟨_,_,_,e⟩ := triple_spec t i
    let x := (triple t i).1
    let y := (triple t i).2.1
    let z := (triple t i).2.2
    have xyz : I f g t x y z := by
      have w:=h (.inr i)
      rw [triple_eval p t o d u i,triple_eval p t o d v i] at w
      exact w
    have xzy := (I3 f g t x y z).1 xyz
    have yxz := (I2 f g t x y z).1 xyz
    have yzx := (I3 f g t y x z).1 yxz
    have zxy := (I2 f g t x z y).1 xzy
    have zyx := (I3 f g t z x y).1 zxy
    rcases triple_cases ab ac bc (hi.symm.trans e) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    all_goals assumption

end MostLikelyDelaunay.SliceCover
