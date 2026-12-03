-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.SliceCover

namespace MostLikelyDelaunay.AffineSlice
open SliceIndices SliceGeometry SlicePerm SliceCover
open QuantilePlane IncirclePolynomial QuantilePredicates TypeClassifier QuantileSigns

theorem reads {n : ℕ} (p : Fin n→Point) (t : Fin n) (o d : Point) :
    ∃ s : Slice n, Reads s (fun u => classify (Function.update p t (moving o d u))) := by
  refine ⟨slice p t o d, ⟨?_,?_⟩⟩
  · intro i h u v
    exact (flat p t o d i h u).trans (flat p t o d i h v).symm
  · intro u v h
    let f:=positions p t o d u
    let g:=positions p t o d v
    obtain ⟨area,circle⟩ := first p t o d u v h
    change fromSigns (signature f)=fromSigns (signature g)
    apply congrArg fromSigns
    apply Prod.ext
    · funext a b c
      change O f g a b c
      by_cases ha : a=t; · subst a; exact area b c
      by_cases hb : b=t; · subst b; exact (O1 f g a t c).2 (area a c)
      by_cases hc : c=t; · subst c; exact (O2 f g a b t).2 ((O1 f g a t b).2 (area a b))
      simp [O,f,g,positions,Function.update_of_ne ha,Function.update_of_ne hb,Function.update_of_ne hc]
    · funext a b c e
      change I f g a b c e
      by_cases ha : a=t; · subst a; exact circle b c e
      by_cases hb : b=t; · subst b; exact (I1 f g a t c e).2 (circle a c e)
      by_cases hc : c=t; · subst c; exact (I2 f g a b t e).2 ((I1 f g a t b e).2 (circle a b e))
      by_cases he : e=t; · subst e; exact (I3 f g a b c t).2 ((I2 f g a b t c).2 ((I1 f g a t b c).2 (circle a b c)))
      simp [I,f,g,positions,Function.update_of_ne ha,Function.update_of_ne hb,
        Function.update_of_ne hc,Function.update_of_ne he]

end MostLikelyDelaunay.AffineSlice
