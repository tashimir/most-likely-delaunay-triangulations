-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellRealizationAssembly
import MostLikelyDelaunay.CellRealizationCost
import MostLikelyDelaunay.OrthogonalSolid

namespace MostLikelyDelaunay.CellRealization

open OrthogonalVisibility RouteGeometry
open VisibilityOutline (outline)

theorem layout_levels {n m} (D : Bars n m) : Function.Injective (fun i => (bar D i).level) := by
  intro i j eq
  by_contra h
  have gap := level_gap D h
  change (level D i:ℤ)=(level D j:ℤ) at eq
  omega

theorem layout_members {n m} (D : Bars n m) (z : Grid) :
    z∈VisibilityOutline.centres D ↔ (∃ i, z∈BarOutline.boundary (outline D i)) ∨
      ∃ e∈List.ofFn (corridor D), z=bridge e := by
  simp only [VisibilityOutline.centres,BarOutline.allCentres,List.mem_append,List.mem_flatMap,List.mem_ofFn]
  constructor
  · rintro (⟨_,⟨i,rfl⟩,hit⟩ | ⟨e,he⟩)
    · exact Or.inl ⟨i,hit⟩
    · exact Or.inr ⟨_,⟨e,rfl⟩,he.symm⟩
  · rintro (⟨i,hi⟩|⟨_,⟨e,rfl⟩,he⟩)
    · exact Or.inl ⟨_,⟨i,rfl⟩,hi⟩
    · exact Or.inr ⟨e,he.symm⟩

theorem layout_degree {n m} (D : Bars n m) (ok : Clear D)
    (local_cycle : ∀ i, ∀ z∈BarOutline.boundary (outline D i),
       degree (BarOutline.boundary (outline D i)) z≤2) :
    ∀ z∈VisibilityOutline.centres D, degree (VisibilityOutline.centres D) z≤3 := by
  exact assembly_degree (chart D ok) (bar D) (fun i => BarOutline.boundary (outline D i))
    _ (fun i => List.mem_ofFn.mpr ⟨i,rfl⟩) (layout_levels D)
    (fun i _ hz => OrthogonalSolid.boundary_solid D ok i hz) local_cycle (layout_members D)

theorem completion_of_visibility {n m} (D : Bars n m) (ok : Clear D)
    (local_cycle : ∀ i, ∀ z∈BarOutline.boundary (outline D i),
       degree (BarOutline.boundary (outline D i)) z≤2)
    (param : Grid → ℚ) (range : ∀ z∈VisibilityOutline.centres D, 0<param z ∧ param z<1/4) :
    let cells := (VisibilityOutline.centres D).map (defaultCell (VisibilityOutline.centres D) param)
    CompletionTheorem.Specification (allSites cells) (centres cells) :=
  complete_degree_three _ _ (layout_degree D ok local_cycle) range

end MostLikelyDelaunay.CellRealization
