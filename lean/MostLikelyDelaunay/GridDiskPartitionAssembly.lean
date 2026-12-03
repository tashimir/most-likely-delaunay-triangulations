-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskIndexedComponent
import MostLikelyDelaunay.GridDiskProducerSuccess

namespace MostLikelyDelaunay.GridDiskPacked
open GridEdgeListProducer GridComponentSeparation GridRealizer GridDiskStars PlaneLayoutGrid RoutingInput

theorem pieces_of_disks (g : Edges n m) (cs : List Table) (D : Fin cs.length → LocalDisk n)
    (tables : ∀ i,component n (D i).rs=some (cs.get i))
    (owner : Fin n → Fin cs.length) (partition : ∀ i (v : Fin n),v.val∈(D i).active ↔ owner v=i)
    (stays : ∀ e,owner (g e).1=owner (g e).2)
    (edges : ∀ e,graph (D (owner (g e).1)).mesh.edges (g e).1.val (g e).2.val)
    (loops : ∀ e,(g e).1≠(g e).2) (simple : ∀ i j,i≠j → g i≠g j ∧ g i≠(g j).swap) :
    Nonempty (Pieces g cs) := by
  classical
  let ids (i : Fin cs.length) := (List.finRange m).filter (fun e => decide (owner (g e).1=i))
  have inIds (i) (e : Fin m) : e∈ids i ↔ owner (g e).1=i := by simp [ids]
  have inc (i) (e : Fin m) (h : e∈ids i) : graph (D i).mesh.edges (g e).1.val (g e).2.val :=
    (inIds i e).1 h ▸ edges e
  let localG i := (D i).graphOf g (ids i) (inc i)
  have specs (i) := (D i).components_certify g (ids i) ((List.nodup_finRange m).filter _)
    (inc i) loops simple _ (tables i)
  choose r loop passed rows using specs
  let xy (i) (j : Fin (D i).active.length) := ((r i).coord j 0,(r i).coord j 1)
  let pos (v : Fin n) := xy (owner v) ((D (owner v)).index v.val ((partition _ _).2 rfl))
  have atKey (i) (v : Fin n) (j : Fin (D i).active.length) (inside : owner v=i)
      (same : (D i).active.get j=v.val) : pos v=xy i j := by
    subst i
    apply congrArg (xy (owner v))
    exact (D _).disk.labels.get_inj_iff.mp (((D _).read_index _ _).trans same.symm)
  have keyAt (i) (v : Fin n) (h : owner v=i) : ∃ j : Fin (D i).active.length,(D i).active.get j=v.val := by
    exact ⟨(D i).index v.val ((partition ..).2 h),(D i).read_index _ _⟩
  have member (i) (v : Fin n) (p : Coord) :
      (v.val,p)∈cs.get i ↔ owner v=i ∧ p=pos v := by
    rw [rows]
    constructor
    · rintro ⟨_,j,read,loc⟩
      have o := (partition i v).1 (read ▸ (D i).active.get_mem j)
      exact ⟨o,loc.symm.trans (atKey i v j o read).symm⟩
    · rintro ⟨o,rfl⟩
      obtain ⟨j,read⟩ := keyAt i v o
      exact ⟨v.isLt,j,read,(atKey i v j o read).symm⟩
  have vertexInj (u v : Fin n) (group : owner u=owner v) (eq : pos u=pos v) : u=v := by
    let i := owner u
    obtain ⟨j,read⟩ := keyAt i u rfl
    obtain ⟨k,read'⟩ := keyAt i v group.symm
    have same := ((atKey i u j rfl read).symm.trans eq).trans (atKey i v k group.symm read')
    have jk := ((r i).drawing (loop i)).distinct same
    exact Fin.ext ((read.symm.trans (congrArg (D i).active.get jk)).trans read')
  refine ⟨⟨owner,pos,fun v i p => member i v p,stays,vertexInj,loops,?_⟩⟩
  intro e f ne group s t hs hs' ht ht' hx hy
  let i := owner (g e).1
  have localEdge (w : Fin m) (grp : owner (g w).1=i) :
      ∃ j : Fin (ids i).length,(ids i).get j=w ∧
        pos (g w).1=xy i ((localG i j).1) ∧ pos (g w).2=xy i ((localG i j).2) := by
    obtain ⟨j,h⟩ := List.mem_iff_get.mp ((inIds i w).2 grp)
    have read := (D i).read_graph g (ids i) (inc i) j
    rw [h] at read
    exact ⟨j,h,atKey i _ _ grp read.1,atKey i _ _ ((stays w).symm.trans grp) read.2⟩
  obtain ⟨j,je,j1,j2⟩ := localEdge e rfl
  obtain ⟨k,kf,k1,k2⟩ := localEdge f group.symm
  have different : j≠k := fun eq => ne ((je.symm.trans (congrArg (ids i).get eq)).trans kf)
  have planar := (GridDrawingCheck.exact_check _).1 (passed i)
  rw [j1,j2,k1,k2] at hx hy
  exact planar j k different s t hs hs' ht ht' hx hy

end MostLikelyDelaunay.GridDiskPacked
