-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskNoCross
import MostLikelyDelaunay.GridDiskComponentDrawing

namespace MostLikelyDelaunay.GridDiskPacked
open GridEdgeListProducer GridDiskPeel GridDiskStars GridDiskLabelTape GridRealizer RoutingInput
open PlaneLayoutGrid

structure LocalDisk (n : ℕ) where
  rs : Rotation
  base : Arc
  active : List ℕ
  rot : ℕ → List ℕ
  tip : ℕ
  mesh : Mesh ℕ
  starts : (arcRows rs).head?=some base
  collarData : collar n rs base=(active,rot,tip)
  disk : Disk base.1 base.2 rot active [base.1,tip,base.2] mesh

namespace LocalDisk
def index (D : LocalDisk n) (v : ℕ) (h : v∈D.active) : Fin D.active.length :=
  ⟨D.active.idxOf v,List.idxOf_lt_length_of_mem h⟩

@[simp] theorem read_index (D : LocalDisk n) (v : ℕ) (h : v∈D.active) : D.active.get (D.index v h)=v :=
  D.active.getElem_idxOf (List.idxOf_lt_length_of_mem h)

def arcIndex (D : LocalDisk n) {u v : ℕ} (e : graph D.mesh.edges u v) : Fin D.active.length × Fin D.active.length :=
  (D.index u ((D.disk.vertices u).2 (D.mesh.edgeVerts _ e (by simp))),
   D.index v ((D.disk.vertices v).2 (D.mesh.edgeVerts _ e (by simp))))

def graphOf (D : LocalDisk n) (g : Edges n m) (ids : List (Fin m))
    (incidence : ∀ e∈ids, graph D.mesh.edges (g e).1.val (g e).2.val) : Edges D.active.length ids.length :=
  fun j => D.arcIndex (incidence (ids.get j) (ids.get_mem j))

theorem read_graph (D : LocalDisk n) (g : Edges n m) (ids : List (Fin m))
    (incidence : ∀ e∈ids, graph D.mesh.edges (g e).1.val (g e).2.val) (j : Fin ids.length) :
    D.active.get ((D.graphOf g ids incidence j).1)=(g (ids.get j)).1.val ∧
    D.active.get ((D.graphOf g ids incidence j).2)=(g (ids.get j)).2.val := by
  simp only [graphOf,arcIndex,read_index,and_self]

theorem components_certify (D : LocalDisk n) (g : Edges n m) (ids : List (Fin m)) (unique : ids.Nodup)
    (incidence : ∀ e∈ids,graph D.mesh.edges (g e).1.val (g e).2.val)
    (noLoop : ∀ e,(g e).1≠(g e).2) (simple : ∀ i j,i≠j → g i≠g j ∧ g i≠(g j).swap)
    (rows : List (ℕ × Coord)) (produced : component n D.rs=some rows) :
    ∃ (r : Ranks (D.graphOf g ids incidence)) (noLoop' : ∀ e,((D.graphOf g ids incidence) e).1≠((D.graphOf g ids incidence) e).2),
      GridDrawingCheck.check (r.drawing noLoop')=true ∧
      ∀ k p,(k,p)∈rows ↔ k<n ∧ ∃ i : Fin D.active.length,D.active.get i=k ∧ (r.coord i 0,r.coord i 1)=p := by
  let localG := D.graphOf g ids incidence
  have read := D.read_graph g ids incidence
  have loop (j : Fin ids.length) : (localG j).1≠(localG j).2 := by
    intro eq
    exact noLoop _ (Fin.ext (((read j).1.symm.trans (congrArg D.active.get eq)).trans (read j).2))
  have simpG (i j : Fin ids.length) (ne : i≠j) : localG i≠localG j ∧ localG i≠(localG j).swap := by
    have diff := simple (ids.get i) (ids.get j) (fun h => ne (unique.get_inj_iff.mp h))
    constructor
    · intro eq
      apply diff.1; apply Prod.ext <;> apply Fin.ext
      · exact ((read i).1.symm.trans (congrArg (fun e => D.active.get e.1) eq)).trans (read j).1
      · exact ((read i).2.symm.trans (congrArg (fun e => D.active.get e.2) eq)).trans (read j).2
    · intro eq
      apply diff.2; apply Prod.ext <;> apply Fin.ext
      · exact ((read i).1.symm.trans (congrArg (fun e => D.active.get e.1) eq)).trans (read j).2
      · exact ((read i).2.symm.trans (congrArg (fun e => D.active.get e.2) eq)).trans (read j).1
  obtain ⟨table,r,h,check,mem,_⟩ := component_drawing D.rs D.base D.starts D.active D.rot D.tip D.collarData
    (disk_noncrossing D.base.1 D.base.2 D.rot) D.disk localG (fun e => (read e).1 ▸ (read e).2 ▸ incidence _ (ids.get_mem e)) loop simpG
  exact ⟨r,loop,check,Option.some.inj (h.symm.trans produced) ▸ mem⟩

end LocalDisk
end MostLikelyDelaunay.GridDiskPacked
