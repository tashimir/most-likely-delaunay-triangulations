-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellRealizationVisibility

namespace MostLikelyDelaunay.CellRealization

open OrthogonalVisibility RouteGeometry
open VisibilityOutline (outline)

def tipFrame : Side → Dir × Dir
  | .lower => (.west,.south)
  | .upper => (.east,.north)

def orientedRole (es : List Corridor) (outgoing incoming : Grid → Dir) (z : Grid) : Role :=
  if z∈es.map bridge then .bridge else .cycle (outgoing z) (incoming z)

private theorem from_tip {e : Corridor} {s : Side} {d : Dir} (h : next (tip e s) d=bridge e) :
    (tipFrame s).2≠opposite (tipFrame s).1 ∧ d=opposite (tipFrame s).2 := by
  cases s <;> cases d <;> simp_all [tipFrame,opposite,turn,next,bridge,tip,Prod.ext_iff]
  omega

theorem layout_contacts {n m} (D : Bars n m) (ok : Clear D) (a b : Grid → Dir)
    (local_steps : ∀ i, ∀ z∈BarOutline.boundary (outline D i), a z≠b z ∧
      ∀ d : Dir, next z d∈BarOutline.boundary (outline D i) → d=a z ∨ d=b z)
    (tips : ∀ i : Fin m, ∀ s,
      (a (tip (corridor D i) s),b (tip (corridor D i) s))=tipFrame s) :
    ContactPattern (VisibilityOutline.centres D) (orientedRole (List.ofFn (corridor D)) a b) := by
  let es := List.ofFn (corridor D)
  have C := chart D ok
  intro z hz
  have bar_mem (i : Fin n) : bar D i∈List.ofFn (bar D) := List.mem_ofFn.mpr ⟨i,rfl⟩
  rcases (layout_members D z).mp hz with ⟨i,hi⟩|⟨e,he,rfl⟩
  · have own := OrthogonalSolid.boundary_solid D ok i hi
    have clear : z∉es.map bridge := by
      intro h
      obtain ⟨e,he,eq⟩ := List.mem_map.mp h
      exact bridge_off_solid C he (bar_mem i) (eq ▸ own)
    change (match orientedRole es a b z with | .cycle x y => _ | .bridge => _)
    simp only [orientedRole,clear,↓reduceIte]
    refine ⟨(local_steps i z hi).1,?_⟩
    intro d hd
    rcases (layout_members D _).mp hd with ⟨j,hj⟩|⟨e,he,h⟩
    · have same : i=j := by
        by_contra h'
        exact vertex_separation C (bar_mem i) (bar_mem j) (fun eq => h' (layout_levels D eq)) own
          (OrthogonalSolid.boundary_solid D ok j hj) (adjacent_close (next_adjacent z d))
      subst j
      rcases (local_steps i z hi).2 d hj with h'|h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · obtain ⟨edge,rfl⟩ := List.mem_ofFn.mp he
      have adj := reverse_adjacent (h ▸ next_adjacent z d)
      obtain ⟨s,_,hz⟩ := (bridge_neighbours C (List.mem_ofFn.mpr ⟨edge,rfl⟩) (bar_mem i)).mp ⟨own,adj⟩
      subst z
      have r := tips edge s
      have outEq : a _=(tipFrame s).1 := congrArg Prod.fst r
      have inEq : b _=(tipFrame s).2 := congrArg Prod.snd r
      exact Or.inr (Or.inr (by simpa only [outEq,inEq] using from_tip h))
  · have present : bridge e∈es.map bridge := List.mem_map.mpr ⟨e,he,rfl⟩
    change (match orientedRole es a b (bridge e) with | .cycle x y => _ | .bridge => _)
    simp only [orientedRole,present,↓reduceIte]
    intro d hd
    rcases (layout_members D _).mp hd with ⟨j,hj⟩|⟨f,hf,h⟩
    · obtain ⟨s,_,eq⟩ := (bridge_neighbours C he (bar_mem j)).mp
          ⟨OrthogonalSolid.boundary_solid D ok j hj,next_adjacent _ d⟩
      cases s <;> cases d <;> simp_all [next,bridge,tip,Prod.ext_iff]
    · by_cases same : e=f
      · subst f
        have bad := h ▸ next_adjacent (bridge e) d
        simp [adjacent] at bad
      · exact False.elim (bridges_apart C he hf same (adjacent_close (h ▸ next_adjacent _ d)))

end MostLikelyDelaunay.CellRealization
