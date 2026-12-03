-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GeometryLabels
import MostLikelyDelaunay.SingleAssembly

namespace MostLikelyDelaunay.GeometryAssembly

open GridCurves CellRealization VoronoiSegment GeometryLabels

def moveCell (r : ℕ) (i : Fin k) (c : Cell) : Cell :=
  {c with pos := (c.pos.1+((r:ℤ)+2)*i.val,c.pos.2)}

theorem cen (r : ℕ) (i : Fin k) (c : Cell) :
    centre (moveCell r i c).pos=Separate.shift r i (centre c.pos) :=
  (Separate.even r i c.pos).symm

theorem sites (r : ℕ) (i : Fin k) (c : Cell) :
    vertices (moveCell r i c)=(vertices c).map (Separate.shift r i) := by
  rw [vertices,vertices,List.map_map]
  apply List.map_congr_left
  intro p _
  dsimp only [Function.comp_apply,place]
  rw [cen]
  apply Prod.ext
  · dsimp [CellRealization.shift,Separate.shift,moveCell]; ring
  · rfl

theorem assembled {ps cs : Separate.Family k}
    (input : ∀ i,DrawingToCells.CompletionInput (ps i) (cs i)) (i : Fin k) (c : Cell)
    (par : 0<c.t ∧ c.t<1/4) (centered : centre c.pos∈cs i) (verts : ∀ p∈vertices c,p∈ps i) :
    let r := Separate.radius ps cs
    let P := Separate.records r ps
    let B := Separate.records r cs
    Nonempty (Chart (CompletionTheorem.output P B) (moveCell r i c)) := by
  intro r P B
  let moved := moveCell r i c
  obtain ⟨_,_,work⟩ := SingleAssembly.complete
  have guard := (work ps cs input).1
  have four := (SingleAssembly.ready input).2.2.2
  have cenMem : centre moved.pos∈B.toFinset := List.mem_toFinset.mpr
    (Separate.mem_records.mpr ⟨i,_,centered,(cen r i c).symm⟩)
  have sub : (vertices moved).toFinset⊆P.toFinset.filter (fun x => sq x (centre moved.pos)=1) := by
    intro p hp
    have member:=List.mem_toFinset.mp hp
    refine Finset.mem_filter.mpr ⟨?_,vertices_unit moved member⟩
    rw [sites] at member
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp member
    exact List.mem_toFinset.mpr (Separate.mem_records.mpr ⟨i,q,verts q hq,rfl⟩)
  have equal:=Finset.eq_of_subset_of_card_le sub (by rw [four _ cenMem,vertices_four moved par.1 par.2])
  apply listOf (c:=moved) guard.1 par
  exact (guard.2.2.2.2.2.1 _ cenMem).trans equal.symm

end MostLikelyDelaunay.GeometryAssembly
