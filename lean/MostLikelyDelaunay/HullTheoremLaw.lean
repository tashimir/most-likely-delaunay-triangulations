-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullCyclicEvents
import MostLikelyDelaunay.HullJitterCoupling
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Data.Fintype.List

namespace MostLikelyDelaunay.HullTheoremLaw
open MeasureTheory ProbabilityTheory Set IncirclePolynomial HullLabelDecoder HullCyclic
open HullAntiConcentration HullJitterCoupling

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

noncomputable def planar (c : Point) (σ : ℝ) : Measure Point :=
  (gaussianReal c.1 (σ^2).toNNReal).prod (gaussianReal c.2 (σ^2).toNNReal)

instance planar_prob (c : Point) (σ : ℝ) : IsProbabilityMeasure (planar c σ) := by
  unfold planar; infer_instance

theorem gaussian_affine (y σ : ℝ) :
    (gaussianReal 0 1).map (fun x : ℝ => y + σ * x) = gaussianReal y (σ^2).toNNReal := by
  have h1 : (fun x : ℝ => y + σ * x) = (fun u => y + u) ∘ (fun x => σ * x) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · ring
  · apply NNReal.eq
    rw [Real.coe_toNNReal _ (sq_nonneg σ)]
    exact mul_one (σ^2)

theorem planar_preserving (c : Point) (σ : ℝ) :
    MeasurePreserving (fun z : Point => c + σ • z) standardPair (planar c σ) := by
  refine ⟨by fun_prop, ?_⟩
  have e : (fun z : Point => c + σ • z) =
      Prod.map (fun x : ℝ => c.1 + σ * x) (fun x : ℝ => c.2 + σ * x) := by
    funext z; rfl
  have hm := Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
    (f := fun x : ℝ => c.1 + σ * x) (g := fun x : ℝ => c.2 + σ * x) (by fun_prop) (by fun_prop)
  rw [e, standardPair, ← hm, gaussian_affine, gaussian_affine]
  rfl

noncomputable def siteLaw {L : Type*} [Fintype L] (c : L → Point) (σ : L → ℝ) :
    Measure (L → Point) :=
  Measure.pi fun j => planar (c j) (σ j)

instance siteLaw_prob {L : Type*} [Fintype L] (c : L → Point) (σ : L → ℝ) :
    IsProbabilityMeasure (siteLaw c σ) := by
  unfold siteLaw; infer_instance

theorem site_preserving {L : Type*} [Fintype L] (c : L → Point) (σ : L → ℝ) :
    MeasurePreserving (site c σ) (Measure.pi fun _ : L => standardPair) (siteLaw c σ) :=
  measurePreserving_pi (fun _ : L => standardPair) (fun j => planar (c j) (σ j))
    (f := fun j (z : Point) => c j + σ j • z) (fun j => planar_preserving (c j) (σ j))

noncomputable def labelLaw {L : Type*} [Fintype L] (c : L → Point) (σ : L → ℝ)
    (H : Finset L) : ℝ :=
  (siteLaw c σ).real {x | ∀ j, j ∈ H ↔ vertex x j}

theorem labels_meas {L : Type*} [Fintype L] [DecidableEq L] (H : Finset L) :
    MeasurableSet {x : L → Point | ∀ j, j ∈ H ↔ vertex x j} :=
  HullEvents.labels_event H

theorem labelLaw_eq {L : Type*} [Fintype L] [DecidableEq L] (c : L → Point) (σ : L → ℝ)
    (H : Finset L) :
    labelLaw c σ H =
      (Measure.pi fun _ : L => standardPair).real {z | ∀ j, j ∈ H ↔ vertex (site c σ z) j} :=
  ((site_preserving c σ).measureReal_preimage (labels_meas H).nullMeasurableSet).symm

theorem vertex_comp {L L' : Type*} (e : L ≃ L') (p : L' → Point) (k : L) :
    vertex (p ∘ e) k ↔ vertex p (e k) := by
  have same : range (fun j : {j : L // j ≠ k} => p (e j)) =
      range (fun j : {j : L' // j ≠ e k} => p j) := by
    ext x
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨⟨e j, fun h => hj (e.injective h)⟩, rfl⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      refine ⟨⟨e.symm j, fun h => hj ?_⟩, by simp⟩
      rw [← h, Equiv.apply_symm_apply]
  simp only [vertex, Function.comp_apply, same]

theorem labelLaw_equiv {L L' : Type*} [Fintype L] [Fintype L'] (e : L ≃ L') (c : L' → Point)
    (σ : L' → ℝ) (H : Finset L) :
    labelLaw (c ∘ e) (σ ∘ e) H = labelLaw c σ (H.map e.toEmbedding) := by
  classical
  have mp := measurePreserving_piCongrLeft (α := fun _ : L' => Point)
    (fun j => planar (c j) (σ j)) e
  have meas : MeasurableSet {y : L' → Point | ∀ j, j ∈ H.map e.toEmbedding ↔ vertex y j} :=
    labels_meas _
  unfold labelLaw siteLaw
  rw [← mp.measureReal_preimage meas.nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq]
  have hx : (MeasurableEquiv.piCongrLeft (fun _ : L' => Point) e x) ∘ e = x := by
    funext j; exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : L' => Point) e x j
  constructor
  · intro h j'
    obtain ⟨j, rfl⟩ := e.surjective j'
    rw [← vertex_comp, hx, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    exact h j
  · intro h j
    have hj := h (e j)
    rw [← vertex_comp, hx, Finset.mem_map_equiv, Equiv.symm_apply_apply] at hj
    exact hj

theorem exists_label_mode {L : Type*} [Fintype L] (c : L → Point) (σ : L → ℝ) :
    ∃ h : Finset L, ∀ z, labelLaw c σ z ≤ labelLaw c σ h :=
  Finite.exists_max (labelLaw c σ)

noncomputable def boundaryLaw {A J : Type*} [Fintype A] [Fintype J] (c : A ⊕ J → Point)
    (σ : A ⊕ J → ℝ) (h : Boundary A J) : ℝ :=
  (siteLaw c σ).real {x | realizes x h}

theorem boundary_meas {A J : Type*} [Fintype A] [Fintype J] (h : Boundary A J) :
    MeasurableSet {x : A ⊕ J → Point | realizes x h} :=
  HullCyclicEvents.boundary_event (p := fun i (x : A ⊕ J → Point) => x i)
    (fun i => measurable_pi_apply i) h

theorem boundaryLaw_eq {A J : Type*} [Fintype A] [Fintype J] (c : A ⊕ J → Point)
    (σ : A ⊕ J → ℝ) (h : Boundary A J) :
    boundaryLaw c σ h =
      (Measure.pi fun _ : A ⊕ J => standardPair).real {z | realizes (site c σ z) h} :=
  ((site_preserving c σ).measureReal_preimage (boundary_meas h).nullMeasurableSet).symm

theorem boundaryLaw_eq_zero {A J : Type*} [Fintype A] [Fintype J] (c : A ⊕ J → Point)
    (σ : A ⊕ J → ℝ) {h : Boundary A J} (hh : ∀ xs : List (A ⊕ J), boundary xs = h → ¬xs.Nodup) :
    boundaryLaw c σ h = 0 := by
  have e : {x : A ⊕ J → Point | realizes x h} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨xs, hb, hs⟩
    exact hh xs hb hs.2.1
  unfold boundaryLaw
  rw [e, measureReal_empty]

theorem exists_boundary_mode {A J : Type*} [Fintype A] [Fintype J] (c : A ⊕ J → Point)
    (σ : A ⊕ J → ℝ) : ∃ h : Boundary A J, ∀ z, boundaryLaw c σ z ≤ boundaryLaw c σ h := by
  classical
  have : Nonempty {l : List (A ⊕ J) // l.Nodup} := ⟨⟨[], List.nodup_nil⟩⟩
  obtain ⟨l, hl⟩ := Finite.exists_max
    (fun l : {l : List (A ⊕ J) // l.Nodup} => boundaryLaw c σ (boundary l.1))
  refine ⟨boundary l.1, fun z => ?_⟩
  by_cases hz : ∃ xs : List (A ⊕ J), boundary xs = z ∧ xs.Nodup
  · obtain ⟨xs, rfl, nd⟩ := hz
    exact hl ⟨xs, nd⟩
  · rw [boundaryLaw_eq_zero c σ (fun xs hb nd => hz ⟨xs, hb, nd⟩)]
    exact measureReal_nonneg

end MostLikelyDelaunay.HullTheoremLaw
