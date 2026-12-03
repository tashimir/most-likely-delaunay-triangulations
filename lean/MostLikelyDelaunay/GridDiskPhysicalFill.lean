-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskCyclicIndex
import MostLikelyDelaunay.GridDiskSpokes
import MostLikelyDelaunay.GridDiskLocalFaces

namespace MostLikelyDelaunay.GridDiskPeel
open GridDiskStars GridDiskCyclicIndex GridDiskMeshGraph GridDiskWalkColours GridDiskCycleColours

variable {V : Type} [DecidableEq V] {a b : V} {R active outer} {M : Mesh V}

theorem fill_disk (D : Disk a b R active outer M) (vs : Fin (B+1) → V)
    (eq : outer=List.ofFn vs) (size : 2≤B) {v es} (walk : Trail (data M) v es v) :
    ∃ c,jump (physicalSides M) c=mark es := by
  have extChart (u : V) (hu : u∈outer) :
      ∃ l r,GridDiskFan.Exterior (triangles M.faces) u (filtered R active u) l r := by
    rw [eq] at hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact ⟨_,_,charts D vs eq size i⟩
  have sound (u : V) : u∉filtered R active u := fun h => no_loop M u ((D.edges u u).1 h)
  have inV (u : V) (h : u∈outer) : u∈M.vertices := (D.vertices u).1 (D.included u h)
  let i : Fin (B+1) := 0
  let p : Fin (B+1) := ⟨prevIndex B i,by unfold prevIndex; split <;> omega⟩
  have ch := charts D vs eq size i
  have prevMem : vs p∈filtered R active (vs i) := by
    obtain ⟨mid,h,_⟩ := ch
    rcases h with h|h
    · exact (GridDiskFan.sector_members h _).2 List.mem_cons_self
    · exact List.mem_reverse.mp ((GridDiskFan.sector_members h _).2 List.mem_cons_self)
  have distinct : vs i≠vs p := fun e => sound _ (e ▸ prevMem)
  let boundaryEdge : Edge M := ⟨{vs i,vs p},(D.edges _ _).1 prevMem⟩
  apply physical_fill M ⟨vs i,inV _ (eq ▸ List.mem_ofFn.mpr ⟨i,rfl⟩)⟩
    ⟨boundaryEdge,boundary_incidence distinct M.faceSize ch (D.stars _)⟩ _ _ walk
  · intro e
    obtain ⟨u,w,ne,pair⟩ := Finset.card_eq_two.mp (M.edgeSize _ e.property)
    have edge : graph M.edges u w := by change {u,w}∈M.edges; rw [←pair]; exact e.property
    have mem := (D.edges u w).2 edge
    rw [pair]
    by_cases on : u∈outer
    · obtain ⟨l,r,chart⟩ := extChart u on
      exact star_incidence ne M.faceSize chart (D.stars _) mem
    · have live : u∈active := (D.vertices u).2 (M.edgeVerts _ edge (by simp))
      obtain ⟨s,t,_,info⟩ := circular_opposites (D.inner u live on) (D.stars u) (D.innerDegree u live on) mem
      exact atMost_two_incident ne M.faceSize (fun z h => (info z).1 h)
  · intro u
    have live := (D.vertices u.val).2 u.property
    suffices cert : ∃ (x : FaceID V) (ns : List V),ns.Perm (filtered R active u.val) ∧ Flanks (edgeSides M.faces) x (ns.map (fun w => {u.val,w})) x by
      obtain ⟨x,ns,order,circ⟩ := cert
      refine ⟨x,_,star_order D u order,?_⟩
      rwa [spokes_map]
    by_cases on : u.val∈outer
    · obtain ⟨l,r,chart⟩ := extChart _ on
      obtain ⟨ns,order,loop⟩ := exterior_loop M.faceSize (sound _) (D.stars _) chart
      exact ⟨none,ns,order,loop⟩
    · obtain ⟨f,loop⟩ := interior_loop M.faceSize (sound _) (D.stars _) (D.innerDegree _ live on) (D.inner _ live on)
      exact ⟨f,_,List.Perm.refl _,loop⟩
end MostLikelyDelaunay.GridDiskPeel
