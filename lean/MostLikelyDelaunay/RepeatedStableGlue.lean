-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GeomTemplate
import MostLikelyDelaunay.StableOutput
import MostLikelyDelaunay.Mode

namespace MostLikelyDelaunay.RepeatedStableGlue
open GeomTemplate GeomTable GeometryLabels Probability
open StabilityFaces StabilityCharts IncirclePolynomial LocalFaces

noncomputable local instance (L : Set ℂ) (x : I→ℂ) : DecidablePred (fun i => x i∉L) := Classical.decPred _

theorem stable {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap : ℕ)
    (cent : Label (sites raw cap)→GridCurves.Point) (σ : ℚ) (L : Set ℂ)
    (N : Set (Label (sites raw cap)→ℂ))
    (keep : ∀ x∉N,let S:=Finset.univ.filter (fun i => x i∉L)
      Preserves (fun i : S => GridCurves.realPoint ((sites raw cap).get i.val)) (fun i : S => Mode.design cent σ x i.val))
    (gen : ∀ x∉N,NoCollinear (Mode.design cent σ x))
    (tests : ∀ x∉N,∀ b : Block cap,∀ q : Cells A.D,(∀ i∈CellReading.support (chart A) b q,x i∉L) →
      let v := (chart A b q).vertex
      let p := Mode.design cent σ x
      let Δ := incircle (p (v 0)) (p (v 1)) (p (v 2)) (p (v 3))
      Δ≠0 ∧ Mode.linear A.contacts t u (fun i => (field i:ℝ)) (label A) b x q=decide (0< -GeometryArea.hand (cell A b q)*Δ)) :
    ∀ x y,x∉N → y∉N → (∀ i,x i∉L) → (∀ i,y i∉L) →
      (∀ b : Block cap, Mode.linear A.contacts t u (fun i => (field i:ℝ)) (label A) b x =
                         Mode.linear A.contacts t u (fun i => (field i:ℝ)) (label A) b y) →
      labelledTriangles (Mode.design cent σ x) Finset.univ=labelledTriangles (Mode.design cent σ y) Finset.univ := by
  classical
  intro x y nx ny cx cy eq
  have allKeep (z : Label (sites raw cap)→ℂ) (hn : z∉N) (clean : ∀ i,z i∉L) :
      Preserves (GridCurves.realPoint ∘ (sites raw cap).get) (Mode.design cent σ z) :=
    StableOutput.all_labels (S:=Finset.univ.filter (fun i => z i∉L))
      (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,clean i⟩) (keep z hn)
  apply StableOutput.full (spec A cap) (fun p : Σ _ : Block cap,Cells A.D => cell A p.1 p.2)
    (covers A cap) (fun w => chart A w.1 w.2) _ _ (allKeep x nx cx) (allKeep y ny cy)
    (gen x nx) (gen y ny) (fun w => Mode.linear A.contacts t u (fun i => (field i:ℝ)) (label A) w.1 x w.2)
  · intro w;exact tests x nx w.1 w.2 (fun i _ => cx i)
  · intro w;obtain ⟨nz,h⟩:=tests y ny w.1 w.2 (fun i _ => cy i)
    exact ⟨nz,(congrFun (eq w.1) w.2).trans h⟩

end MostLikelyDelaunay.RepeatedStableGlue
