-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilityCandidates
import MostLikelyDelaunay.GeometryLabels

open MeasureTheory
open scoped InnerProductSpace
namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility CycleRecords BarOutline VisibilityOutline CellRealization

theorem cell_count (D : Bars n m) :
    Fintype.card (Sigma (Id D)) + m = (VisibilityOutline.centres D).length := by
  have lengths (v : Fin n) : (rows D v).length=(boundary (outline D v)).length := by
    simpa [rows,walk] using congrArg List.length (middle (walk D v))
  simp [VisibilityOutline.centres,allCentres,List.length_flatMap,List.map_ofFn,List.sum_ofFn,
    Fintype.card_sigma,Id,lengths,Function.comp_def]

abbrev Cells (D : Bars n m) := Sigma (Id D) ⊕ Fin m
abbrev Slots (D : Bars n m) := SiteProjection.Slot (Sigma (Id D)) (Fin m)

def actualCell (D : Bars n m) (t u : ℚ) : Cells D → Cell
  | .inl q => cycleRecord t (window D q.2)
  | .inr e => bridgeCell (RouteGeometry.bridge (corridor D e)) u

theorem cell_mem (D : Bars n m) (t u : ℚ) (a : Cells D) :
    actualCell D t u a∈records D t u := by
  simp only [records,cells,List.mem_append,List.mem_flatMap,List.mem_ofFn,List.mem_map]
  cases a with
  | inl q => exact .inl ⟨_,⟨q.1,rfl⟩,window D q.2,(rows D q.1).get_mem q.2,rfl⟩
  | inr e => exact .inr ⟨_,⟨e,rfl⟩,rfl⟩

def owner (D : Bars n m) : Slots D → Cells D × Fin 4
  | .inl (.inl q) => (.inl q,0)
  | .inl (.inr q) => (.inl q,2)
  | .inr (.inl q) => (.inl q,3)
  | .inr (.inr (.inl e)) => (.inr e,0)
  | .inr (.inr (.inr e)) => (.inr e,3)

def point (D : Bars n m) (t u : ℚ) (a : Slots D) :=
  GeometryLabels.site (actualCell D t u (owner D a).1) (owner D a).2

theorem selected_mem (D : Bars n m) (t u : ℚ) (a : Slots D) :
    point D t u a ∈ allSites (records D t u) :=
  List.mem_flatMap.mpr ⟨_,cell_mem D t u _,List.getElem_mem ..⟩

def directionAt (D : Bars n m) (t u : ℚ) (a : Slots D) : ℂ :=
  let c:=centre (actualCell D t u (owner D a).1).pos
  let p:=point D t u a
  ⟨(p.1:ℝ)-(c.1:ℝ),(p.2:ℝ)-(c.2:ℝ)⟩

theorem direction_unit (D : Bars n m) (t u : ℚ) (a : Slots D) : ‖directionAt D t u a‖=1 := by
  let cell:=actualCell D t u (owner D a).1
  let c:=centre cell.pos
  let p:=point D t u a
  have on : VoronoiSegment.sq p c=1 := vertices_unit cell (List.getElem_mem ..)
  have sq : ((p.1:ℝ)-(c.1:ℝ))^2+((p.2:ℝ)-(c.2:ℝ))^2=1 := by
    exact_mod_cast on
  rw [← Real.sqrt_sq (norm_nonneg _),Complex.sq_norm]
  change Real.sqrt (((p.1:ℝ)-(c.1:ℝ))*((p.1:ℝ)-(c.1:ℝ))+((p.2:ℝ)-(c.2:ℝ))*((p.2:ℝ)-(c.2:ℝ)))=1
  rw [←pow_two,←pow_two,sq,Real.sqrt_one]

end MostLikelyDelaunay.Probability
