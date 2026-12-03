-- Supports "How misleading can the centres be?" in the paper.
import MostLikelyDelaunay.GaussianFourEvent

namespace MostLikelyDelaunay.GeometryNeighborhood
open IncirclePolynomial StabilityFaces StabilityGeneric Reduction
open TypeClassifier Filter MeasureTheory
open scoped Topology

private theorem sign_near {X : Type*} [TopologicalSpace X] {x : X} {f : X → ℝ}
    (cont : Continuous f) (nz : f x≠0) :
    ∀ᶠ y in 𝓝 x, QuantileSigns.sign (f y)=QuantileSigns.sign (f x) := by
  rcases lt_or_gt_of_ne nz with neg|pos
  · filter_upwards [cont.continuousAt.eventually_lt continuousAt_const neg] with y hy
    simp [QuantileSigns.sign,hy,neg]
  · filter_upwards [continuousAt_const.eventually_lt cont.continuousAt pos] with y hy
    simp [QuantileSigns.sign,hy.not_gt,hy.ne',pos.not_gt,pos.ne']

private theorem area_rep {n} (a b c : Fin n) (dup : a=b ∨ a=c ∨ b=c) (p : Sites (Fin n)) :
    area p a b c=0 := by
  rcases dup with rfl|rfl|rfl <;> unfold area orient <;> ring

private theorem test_rep {n} (a b c j : Fin n) (dup : a=b ∨ a=c ∨ a=j ∨ b=c ∨ b=j ∨ c=j)
    (p : Sites (Fin n)) : test p a b c j=0 := by
  rcases dup with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold test incircle orient <;> ring

theorem neighborhood {n} (p : Sites (Fin n)) (col : NoCollinear p) (circ : NoCocircular p) :
    ∀ᶠ q in 𝓝 p, classify q=classify p := by
  have orientEach (a b c : Fin n) : ∀ᶠ q in 𝓝 p,
      QuantileSigns.sign (area q a b c)=QuantileSigns.sign (area p a b c) := by
    by_cases h : a=b ∨ a=c ∨ b=c
    · exact Eventually.of_forall fun q=>by rw [area_rep _ _ _ h q,area_rep _ _ _ h p]
    · push Not at h
      exact sign_near (by unfold area orient;fun_prop) (col _ _ _ h.1 h.2.1 h.2.2)
  have testEach (a b c j : Fin n) : ∀ᶠ q in 𝓝 p,
      QuantileSigns.sign (test q a b c j)=QuantileSigns.sign (test p a b c j) := by
    by_cases h : a=b ∨ a=c ∨ a=j ∨ b=c ∨ b=j ∨ c=j
    · exact Eventually.of_forall fun q=>by rw [test_rep _ _ _ _ h q,test_rep _ _ _ _ h p]
    · push Not at h
      exact sign_near (by unfold test incircle normSq orient;fun_prop)
        (circ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
  have orientAll := Filter.eventually_all.mpr (fun a=> Filter.eventually_all.mpr (fun b=>Filter.eventually_all.mpr (orientEach a b)))
  have testAll := Filter.eventually_all.mpr (fun a=>Filter.eventually_all.mpr (fun b=>Filter.eventually_all.mpr (fun c=>Filter.eventually_all.mpr (testEach a b c))))
  filter_upwards [orientAll,testAll] with q A B
  apply congrArg fromSigns
  exact Prod.ext (funext fun a=>funext fun b=>funext (A a b))
    (funext fun a=>funext fun b=>funext fun c=>funext (B a b c))

end MostLikelyDelaunay.GeometryNeighborhood
