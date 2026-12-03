-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPartitionAssembly

namespace MostLikelyDelaunay.GridDiskPacked
open GridEdgeListProducer GridComponentSeparation GridDiskPeel GridDiskStars GridContourPeeling
open PlaneEmbeddingForest RoutingInput

def LocalDisk.rows (D : LocalDisk n) : Table := (component n D.rs).getD []

theorem LocalDisk.returns (D : LocalDisk n) : component n D.rs=some D.rows := by
  obtain ⟨out,exec,_,_⟩ := D.disk.peels
  have hit : component n D.rs=some (fromRemovals n D.base D.active out.steps) := by
    unfold component
    rw [D.starts]
    dsimp only [Bind.bind,Option.bind]
    rw [D.collarData]
    dsimp only
    rw [exec]
    rfl
  simp [LocalDisk.rows,hit]

private def address (es : List (Port n)) (v : Fin n) (h : v∈roots es) : Fin (roots es).length :=
  ⟨(roots es).idxOf v,List.idxOf_lt_length_of_mem h⟩

private theorem address_get (es : List (Port n)) (i : Fin (roots es).length) :
    address es ((roots es).get i) ((roots es).get_mem i)=i := by
  apply Fin.ext
  exact ((List.nodup_finRange n).filter _).idxOf_getElem i.val i.isLt

theorem compute_of_disks (es : List (Port n)) (disk : Fin (roots es).length → LocalDisk n)
    (rotationAt : ∀ i,rotation es ((roots es).get i)=some (disk i).rs)
    (owner : Fin n → Fin (roots es).length)
    (partition : ∀ i (v : Fin n),v.val∈(disk i).active ↔ owner v=i)
    (stays : ∀ e,owner (es.get e).1=owner (es.get e).2)
    (inc : ∀ e,graph (disk (owner (es.get e).1)).mesh.edges (es.get e).1.val (es.get e).2.val)
    (loops : ∀ e,(es.get e).1≠(es.get e).2)
    (simple : ∀ i j,i≠j → es.get i≠es.get j ∧ es.get i≠(es.get j).swap) :
    ∃ out : Output es,compute es=some out := by
  let row (v : Fin n) := if h : v∈roots es then (disk (address es v h)).rows else []
  have produced (v) (h : v∈roots es) : ∃ rs,rotation es v=some rs ∧ component n rs=some (row v) := by
    let i := address es v h
    have get : (roots es).get i=v := (roots es).getElem_idxOf (List.idxOf_lt_length_of_mem h)
    exact ⟨(disk i).rs,get ▸ rotationAt i,by simpa only [row,h,dite_true,i] using (disk i).returns⟩
  let cs := (roots es).map row
  have len : cs.length=(roots es).length := List.length_map _
  let localD (i : Fin cs.length) := disk (i.cast len)
  let key (v : Fin n) := (owner v).cast len.symm
  have rows (i : Fin cs.length) : component n (localD i).rs=some (cs.get i) := by
    let j := i.cast len
    have mem := (roots es).get_mem j
    have read : cs.get i=row ((roots es).get j) := by simp [cs,j]
    rw [read]
    simpa only [row,mem,dite_true,address_get] using (disk j).returns
  have part (i) (v : Fin n) : v.val∈(localD i).active ↔ key v=i := by
    change _∈(disk (i.cast len)).active ↔ _
    rw [partition]
    constructor
    · intro h; apply Fin.ext; exact congrArg (fun z : Fin (roots es).length => z.val) h
    · intro h; apply Fin.ext; exact congrArg (fun z : Fin cs.length => z.val) h
  obtain ⟨P⟩ := pieces_of_disks es.get cs localD rows key part
    (fun e => congrArg (Fin.cast len.symm) (stays e)) (fun e => inc e) loops simple
  obtain ⟨out,done,_⟩ := compute_succeeds es row produced P
  exact ⟨out,done⟩

end MostLikelyDelaunay.GridDiskPacked
