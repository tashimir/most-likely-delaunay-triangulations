-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarCharts

namespace MostLikelyDelaunay.GridCollarRing
open GridTriangularCollar GridCollarMesh GridDiskStars GridDiskFan

variable {D V F : Type} (M : MapData D V F)

private theorem three_spokes (p : D × Side) :
    around M p≠p ∧ around M (around M p)≠p := by
  obtain ⟨d,s⟩ := p
  have one : M.step.symm d≠d := by
    intro e
    have fixed : d=M.step d := by simpa using congrArg M.step e
    exact M.face_long d (by rw [←fixed,←fixed])
  have two : M.step.symm (M.step.symm d)≠d := by
    intro e
    have fixed : d=M.step (M.step d) := by simpa using congrArg (fun x => M.step (M.step x)) e
    exact M.face_long d fixed.symm
  cases s <;> simp [around,GridTriangularCollar.opposite,next,turn,one,two]

variable [DecidableEq D] [DecidableEq V] [DecidableEq F] [Fintype D]
  (simple : ∀ d e,M.tail d=M.tail e → M.tail (M.rev d)=M.tail (M.rev e) → d=e)

include simple in
theorem degree_three (p : D × Side) {ns : List (Node V D F)}
    (neighbours : ∀ b,b∈ns ↔ graph (GridCollarCells.edges M) (start M p) b) :
    3≤ns.length := by
  let q := around M p
  let z := around M q
  have origQ : start M q=start M p := around_start M _
  have origZ : start M z=start M p := (around_start M q).trans origQ
  have diff := three_spokes M p
  have xq : tip M p≠tip M q := fun eq => diff.1 (simple_darts M simple _ _ origQ eq.symm)
  have xz : tip M p≠tip M z := fun eq => diff.2 (simple_darts M simple _ _ origZ eq.symm)
  have qz : tip M q≠tip M z := fun eq => (three_spokes M q).1
    (simple_darts M simple _ _ (around_start M q) eq.symm)
  have has (a : D × Side) (h : start M a=start M p) : tip M a∈ns :=
    (neighbours _).2 ((adjacent_iff M _ _).2 ⟨a,h,rfl⟩)
  have subset : ({tip M p,tip M q,tip M z} : Finset _)⊆ns.toFinset := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact List.mem_toFinset.mpr (has p rfl)
    · exact List.mem_toFinset.mpr (has q origQ)
    · exact List.mem_toFinset.mpr (has z origZ)
  have size := Finset.card_le_card subset
  simpa [xq,xz,qz] using size.trans (List.toFinset_card_le ns)

end MostLikelyDelaunay.GridCollarRing

namespace MostLikelyDelaunay.GridRecoveredDisk

open GridForest PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingPorts PlaneEmbeddingXor
  PlaneEmbeddingRotationRows PlaneEmbeddingProducer PlaneEmbeddingHandshake PlaneEmbeddingSplice
  BitGridInputEmbedding BitGridInputOrbitTransfer BitGridInputFirstReturn GridTriangularCollar
  GridRecoveredMap GridCollarMesh GridCollarRing GridDiskStars GridDiskFan

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n}
variable (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup)
    {P : Component n} (hp : (blocks es)[v]=some P) (r : Row (n+1))

theorem outgoing : Function.Surjective (start (mapData degree simple hp r)) := by
  let M := mapData degree simple hp r
  intro u
  cases u with
  | corner d => exact ⟨(d,.ca),rfl⟩
  | hub f =>
    obtain ⟨d,h⟩ := covers degree simple hp r f
    exact ⟨(d,.hc),congrArg Node.hub h⟩
  | old w =>
    have h := degree w.val
    have ne : atVertex es w.val≠[] := fun eq => by simp [eq] at h
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨mem,first⟩ := List.mem_filter.mp ha
    have eq : a.1=w.val := beq_iff_eq.mp first
    let d : Dart es v := ⟨a,mem,eq ▸ (Finset.mem_filter.mp w.property).2⟩
    exact ⟨(d,.ab),congrArg Node.old (Subtype.ext eq)⟩

noncomputable section

local instance chartFaceFintype : Fintype (Classes (forward degree simple hp r)) := Fintype.ofFinite _
local instance chartFaceDec : DecidableEq (Classes (forward degree simple hp r)) := Classical.decEq _

theorem charted_vertices (u : Node (Vertex es v) (Dart es v) (Classes (forward degree simple hp r))) :
    let M := mapData degree simple hp r
    let T := GridCollarCells.triangles M
    ∃ ns : List _, ns.Nodup ∧ 3≤ns.length ∧
      (∀ b,b∈ns ↔ graph (GridCollarCells.edges M) u b) ∧ Interior (triangles T) u ns ∧
      (∀ z : Dart es v × Fin 3, u∉GridCollarCells.triangle M z →
        Interior (triangles (T.erase (GridCollarCells.triangle M z))) u ns) ∧
      (∀ l r,u≠l → u≠r → l≠r → triangles T u l r →
        Exterior (triangles (T.erase {u,l,r})) u ns l r) := by
  let M := mapData degree simple hp r
  obtain ⟨p,rfl⟩ := outgoing degree simple hp r u
  obtain ⟨ns,nd,ngb,chart⟩ := cyclic_star M (simple_dart (es:=es) (v:=v))
    (collar_vertex_orbit degree simple hp r) p
  have bound := degree_three M (simple_dart (es:=es) (v:=v)) p ngb
  exact ⟨ns,nd,bound,ngb,chart,fun _ away => GridCollarBoundary.interior away chart,
    fun _ _ ul ur lr => GridCollarBoundary.puncture ul ur lr nd bound chart⟩

end
end MostLikelyDelaunay.GridRecoveredDisk
