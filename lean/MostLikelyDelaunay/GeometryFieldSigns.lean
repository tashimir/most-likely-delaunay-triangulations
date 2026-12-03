-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GeometryFieldTests
import MostLikelyDelaunay.GeometryFieldBounds
import MostLikelyDelaunay.Mode

namespace MostLikelyDelaunay.GeometryFieldSigns
open OrthogonalVisibility Probability GeometryLabels GeometryFields GeometryRays
open GeometryAssembly IncirclePolynomial IncircleStability
open scoped InnerProductSpace

noncomputable def score {D : Bars n m} (H : GridCellContactModel.Contacts D)
    (t u field : Fin k→ℚ) (lab : Fin k→Slots D→I) (b : Fin k) (x : I→ℂ) (q : Cells D) :=
    Pattern.value (CycleMarginals.flatten (NonconstantBlock.fieldCycles (cycle D (t b)) (marked D H) (-(field b:ℝ))))
      (bridges D H (u b)) (SiteProjection.state (lab b) (fun p z => inner ℝ (directionAt D (t b) (u b) p) z) x) q

theorem tested {D : Bars n m} (H : GridCellContactModel.Contacts D) (r : ℕ)
    (t u field : Fin k→ℚ) (xs : List GridCurves.Point) (lab : Fin k→Slots D→Label xs)
    (inj : Function.Injective (fun w : Σ _ : Fin k,Slots D => lab w.1 w.2)) (hf : ∀ b,|field b|≤1)
    (b : Fin k) (q : Cells D) (ch : Chart xs (moveCell r b (actualCell D (t b) (u b) q)))
    (reads : ∀ i,lab b (slot H q i)=ch.vertex i) (cent jit : Label xs→GridCurves.Point)
    {σ : ℚ} {τ R : ℝ} (hσ : (0:ℝ)<σ) (hτ : 0<τ) (hτ1 : τ≤1)
    (scale : (σ:ℝ)*(R+2)^2≤τ/320) (coarse : (σ:ℝ)*(R+2)≤1)
    (ht : 0<t b ∧ t b<1/4) (hu : 0<u b ∧ u b<1/4)
    (centers : ∀ j,cent j=xs.get j+σ • globalOffset H t u field lab j+jit j)
    (tiny : ∀ j,Box ((σ:ℝ)*τ/32) (GridCurves.realPoint (jit j)))
    (x : Label xs→ℂ) (small : ∀ i,‖x (ch.vertex i)‖≤R) (gap : τ < |score H t u field lab b x q|) :
    let P i:=Mode.design cent σ x (ch.vertex i)
    let Δ:=incircle (P 0) (P 1) (P 2) (P 3)
    Δ≠0 ∧ Mode.linear H t u (fun b => (field b:ℝ)) lab b x q =
      decide (0< -GeometryArea.hand (moveCell r b (actualCell D (t b) (u b) q))*Δ) := by
  intro P Δ
  let c:=moveCell r b (actualCell D (t b) (u b) q)
  let F i:=globalOffset H t u field lab (ch.vertex i)
  let V i:=vel (x (ch.vertex i)) (complexOf (F i))
  let Z i:=GridCurves.realPoint (jit (ch.vertex i))
  have feq (i) : F i=offset H (t b) (u b) (field b) (slot H q i) := by
    change globalOffset H t u field lab (ch.vertex i)=_;rw [←reads i,on_label H t u field lab inj]
  have val : GeometryLinear.linear c V=score H t u field lab b x q := by
    have eq (i) : V i=vel (x (lab b (slot H q i))) (complexOf (offset H (t b) (u b) (field b) (slot H q i))) := by
      dsimp only [V];rw [reads,feq]
    rw [funext eq];exact GeometryFieldTests.scalar H (t b) (u b) (field b) r b (fun p => x (lab b p)) q
  have move (i) : P i=GridCurves.realPoint (site c i)+DecisionPerturbation.move σ (V i) (Z i) := by
    dsimp only [P,Mode.design]
    rw [centers]
    rw [←ch.reads]
    exact GeometryFieldTests.design_identity ..
  have vb (i) : Box (R+1) (V i) := by
    have oo:=global_bound H t u field lab inj hf (ch.vertex i)
    have rx:=(Complex.abs_re_le_norm (x (ch.vertex i))).trans (small i)
    have ry:=(Complex.abs_im_le_norm (x (ch.vertex i))).trans (small i)
    exact ⟨(abs_add_le ..).trans (add_le_add rx oo.1),(abs_add_le ..).trans (add_le_add ry oo.2)⟩
  obtain ⟨nz,matchSign⟩:=GeometryLinear.at_cell c (parameter D q ht hu) P V Z hσ hτ hτ1 scale coarse
    move vb (fun i => tiny _) (val ▸ gap)
  refine ⟨nz,?_⟩
  rw [val] at matchSign
  change (if 0<score H t u field lab b x q then true else false)=_
  change (if 0<score H t u field lab b x q then true else false)=decide (0< -GeometryArea.hand c * incircle (P 0) (P 1) (P 2) (P 3))
  by_cases good : 0<score H t u field lab b x q
  · simpa only [good,ite_true] using (decide_eq_true (matchSign.mpr good)).symm
  · simpa only [good,ite_false] using (decide_eq_false (fun h => good (matchSign.mp h))).symm

end MostLikelyDelaunay.GeometryFieldSigns
