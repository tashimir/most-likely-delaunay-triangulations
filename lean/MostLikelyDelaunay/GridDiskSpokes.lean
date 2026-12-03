-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskMeshFaces
import MostLikelyDelaunay.GridDiskPeelState
import MostLikelyDelaunay.GridDiskDualLoops

namespace MostLikelyDelaunay.GridDiskMeshGraph
open GridDiskPeel GridDiskStars GridDiskWalkColours

variable {V : Type} [DecidableEq V] {M : Mesh V}
def spokes (u : V) (ns : List V) (valid : ∀ x∈ns,graph M.edges u x) : List (Edge M) :=
  ns.attach.map (fun x => ⟨{u,x.val},valid x.val x.property⟩)

theorem spokes_map (u : V) (ns : List V) (valid : ∀ x∈ns,graph M.edges u x) :
    (spokes u ns valid).map Subtype.val=ns.map (fun x => {u,x}) := by
  simp [spokes,List.map_map,Function.comp_def]

theorem spokes_member (u : V) (ns : List V) (valid : ∀ x∈ns,graph M.edges u x) (e : Edge M) :
    e∈spokes u ns valid ↔ ∃ x∈ns,e.val={u,x} := by
  constructor
  · rintro h
    obtain ⟨x,_,eq⟩ := List.mem_map.mp h
    exact ⟨x.val,x.property,(congrArg Subtype.val eq).symm⟩
  · rintro ⟨x,hx,eq⟩
    exact List.mem_map.mpr ⟨⟨x,hx⟩,List.mem_attach ..,Subtype.ext eq.symm⟩

theorem pair_second {u x y : V} (hx : x≠u) (h : ({u,x}: Finset V)={u,y}) : x=y := by
  have mem : x∈({u,y}: Finset V) := h ▸ (by simp : x∈({u,x}: Finset V))
  simpa [hx] using mem

theorem star_order {a b : V} {R active outer} (D : Disk a b R active outer M)
    (u : Vertex M) {ns : List V} (order : ns.Perm (filtered R active u.val)) :
    let valid := (fun x hx => (D.edges u.val x).1 (order.mem_iff.1 hx))
    ((data M).star u).Perm (spokes u.val ns valid) := by
  intro valid
  have simple : ns.Nodup := order.nodup_iff.2 (D.stars _)
  have noLoop (x : V) (hx : x∈ns) : x≠u.val := fun eq => no_loop M u.val (eq ▸ valid x hx)
  have unique : (spokes u.val ns valid).Nodup := by
    apply List.Nodup.map_on
    · intro x _ y _ h
      exact Subtype.ext (pair_second (noLoop x.val x.property) (congrArg Subtype.val h))
    · exact simple.attach
  apply (List.perm_ext_iff_of_nodup ((data M).nodup _) unique).2
  intro e
  change e∈(Finset.univ.filter (fun f : Edge M => u.val∈f.val)).toList ↔ _
  rw [spokes_member,Finset.mem_toList,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  constructor
  · intro hu
    obtain ⟨x,y,_,eq⟩ := Finset.card_eq_two.mp (M.edgeSize e.val e.property)
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with h|h
    · exact ⟨y,order.mem_iff.2 ((D.edges _ _).2 (by simpa only [graph,h,←eq] using e.property)),by rw [h,eq]⟩
    · exact ⟨x,order.mem_iff.2 ((D.edges _ _).2 (by simpa only [graph,h,Finset.pair_comm y x,←eq] using e.property)),by rw [h,eq,Finset.pair_comm]⟩
  · rintro ⟨x,_,h⟩; simp [h]
end MostLikelyDelaunay.GridDiskMeshGraph
