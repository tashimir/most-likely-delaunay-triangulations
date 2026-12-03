-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.Prepared
import MostLikelyDelaunay.FaceCostGeometry

namespace MostLikelyDelaunay.GuardNoise
open GeometryFields IncircleStability GeometryLabels StabilityCompletion
open StabilityFaces StabilityPrecision LocalCircumdisk IncirclePolynomial SiteMotion

theorem width_bound (xs : List GridCurves.Point) (i : Label xs) :
    RationalClearanceBits.pointBound (xs.get i) (FaceCost.width xs) := by
  have inList:=FaceCost.width_le_of_mem (xs.get_mem i)
  change FaceCost.width (xs.get i).1+FaceCost.width (xs.get i).2+1≤FaceCost.width xs at inList
  exact ⟨CompletionBudget.bounded_mono (FaceCost.ratBound _) (by omega),
    CompletionBudget.bounded_mono (FaceCost.ratBound _) (by omega)⟩

private theorem radius_le {z : Point} {d : ℝ} (h : IncircleStability.Box d z) : radius z≤2*d := by
  have nn := (abs_nonneg _).trans h.1
  have x := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have y := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [sq_abs] at x y
  unfold radius normSq
  apply Real.sqrt_le_iff.mpr
  exact ⟨by linarith,by nlinarith only [x,y,sq_nonneg d]⟩

theorem confined {B : ℕ} {ps cs : List GridCurves.Point} {L : Type*} (idx : L→Labels ps cs)
    (wide : ∀ i : Labels ps cs,RationalClearanceBits.pointBound ((CompletionTheorem.output ps cs).get i) B)
    (off : Labels ps cs→GridCurves.Point) (field : ∀ i,Box 1 (GridCurves.realPoint (off i)))
    {BR BT : ℕ} {R d : ℝ} {τ : ℚ} (ht : 0<τ) (ht1 : τ≤1)
    (hr : 0≤R) (cap : R+2≤(2:ℝ)^BR) (tol : 1/(2:ℝ)^BT≤(τ:ℝ)) (md : 1/(2:ℝ)^BT≤d)
    (x : Labels ps cs→ℂ) (h : ∀ i,‖x (idx i)‖≤R) :
    let σ:= dyadic B BR BT
    let q i:=Mode.design (cent (CompletionTheorem.output ps cs) off σ τ) σ x (idx i)
    Preserves (fun i=>base ps cs (idx i)) q ∧
      ∀ i,LocalCircumdisk.radius (q i-base ps cs (idx i))≤1/800 ∧
        LocalCircumdisk.radius (q i-base ps cs (idx i))≤d/800 := by
  intro σ q
  have pos : 0<σ := by dsimp [σ,dyadic];positivity
  obtain ⟨pos',small,safe,_,one,tiny'⟩:=all_budgets (B:=B) hr cap tol md
  have moves i : IncircleStability.Box ((σ:ℝ)*(R+2)) (q i-base ps cs (idx i)) :=
    SiteMotion.noisy _ off pos ht ht1 x (idx i) (h i) (field _)
  refine ⟨preserves_strict (p:=fun i => (CompletionTheorem.output ps cs).get (idx i)) (B:=B)
    (fun i=>wide (idx i)) (fun i=>moves i) (mul_nonneg pos'.le (by linarith)) small safe,?_⟩
  exact fun i=>⟨(radius_le (moves i)).trans one,(radius_le (moves i)).trans tiny'⟩

end MostLikelyDelaunay.GuardNoise
