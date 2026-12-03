-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPackedTables
import MostLikelyDelaunay.GridComponentJoin

namespace MostLikelyDelaunay.GridDiskPacked.Pieces
open GridEdgeListProducer GridComponentSeparation PlaneLayoutGrid RoutingInput
variable {g : Edges n m} {cs : List Table}

private theorem left_of (P : Pieces g cs) (u v : Fin n) (ord : P.component u<P.component v) :
    (P.point u).1<(P.point v).1 := by
  have delta := offsets cs (P.component u) (P.component v) ord
  have small := inside (cs.get (P.component u)) (u.val,P.localPoint u) ((P.rows ..).2 ⟨rfl,rfl⟩)
  change (P.localPoint u).1<span (cs.get (P.component u)) at small
  change (P.localPoint u).1 + offset cs ↑(P.component u) < (P.localPoint v).1 + offset cs ↑(P.component v)
  omega

theorem points_injective (P : Pieces g cs) : Function.Injective P.point := by
  intro u v eq
  rcases lt_trichotomy (P.component u) (P.component v) with ord|same|ord
  · exact (ne_of_lt (left_of P u v ord) (congrArg Prod.fst eq)).elim
  · apply P.distinct _ _ same
    apply Prod.ext
    · have xs := congrArg Prod.fst eq
      simp only [point,shift,same] at xs
      omega
    · simpa only [point,shift] using congrArg Prod.snd eq
  · exact (ne_of_lt (left_of P v u ord) (congrArg Prod.fst eq.symm)).elim

def segmentAt (P : Pieces g cs) (e : Fin m) : Segment :=
  ⟨e.val,((g e).1.val,P.localPoint (g e).1),((g e).2.val,P.localPoint (g e).2)⟩

def componentSegs (P : Pieces g cs) (i : Fin cs.length) :=
  ((List.finRange m).filter fun e => decide (P.component (g e).1=i)).map P.segmentAt

def blocks (P : Pieces g cs) : List (Table × List Segment) :=
  List.ofFn (fun i : Fin cs.length => (cs.get i,P.componentSegs i))

private theorem local_ok (P : Pieces g cs) (i : Fin cs.length) :
    Supported (cs.get i) (P.componentSegs i) ∧ Planar (P.componentSegs i) := by
  constructor
  · intro e h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have group : P.component (g j).1=i := of_decide_eq_true (List.mem_filter.mp hj).2
    exact ⟨(P.rows ..).2 ⟨group,rfl⟩,(P.rows ..).2 ⟨(P.stays j).symm.trans group,rfl⟩⟩
  · intro e he f hf ne s t hs ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hf
    have gj : P.component (g j).1=i := of_decide_eq_true (List.mem_filter.mp hj).2
    have gl : P.component (g l).1=i := of_decide_eq_true (List.mem_filter.mp hl).2
    exact P.planar j l (fun eq => ne (eq ▸ rfl)) (gj.trans gl.symm) s t hs.1 hs.2 ht.1 ht.2

private theorem provenance (bs : List (Table × List Segment)) (k : ℕ) (c : Table × List Segment)
    (inList : c∈bs) (e : Segment) (inPart : e∈c.2) :
    ∃ f∈segments bs k, f.id=e.id ∧ f.a.1=e.a.1 ∧ f.b.1=e.b.1 := by
  induction bs generalizing k with
  | nil => simp at inList
  | cons b bs ih =>
    rcases List.mem_cons.mp inList with rfl|tail
    · exact ⟨shiftSeg k e,List.mem_append_left _ (List.mem_map_of_mem inPart),rfl,rfl,rfl⟩
    · obtain ⟨f,h,id,ends⟩ := ih (k+span b.1) tail
      exact ⟨f,List.mem_append_right _ h,id,ends⟩

def drawing (P : Pieces g cs) : GridInput n m where
  g := g
  x v := (P.point v).1
  y v := (P.point v).2
  distinct := by intro i j h; apply P.points_injective; exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  loopless := P.noLoop

theorem drawing_ok (P : Pieces g cs) : meetsOnlyAtEnds P.drawing := by
  have rows : P.blocks.map Prod.fst=cs := by
    apply List.ext_getElem
    · simp [blocks]
    · intro i h h'; simp [blocks]
  obtain ⟨supports,plane⟩ := assemble P.blocks 0 (by
    intro c h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact local_ok P i)
  rw [rows] at supports
  have locate (e : Fin m) : ∃ f∈segments P.blocks 0, f.id=e.val ∧
      f.a.2=P.point (g e).1 ∧ f.b.2=P.point (g e).2 := by
    let i := P.component (g e).1
    obtain ⟨f,hf,id,src,tgt⟩ := provenance P.blocks 0 (cs.get i,P.componentSegs i)
      (List.mem_ofFn.mpr ⟨i,rfl⟩) (P.segmentAt e) (List.mem_map.mpr ⟨e,by simp [i],rfl⟩)
    have ha := (supports f hf).1
    have hb := (supports f hf).2
    change f.a.1=(g e).1.val at src
    change f.b.1=(g e).2.val at tgt
    change (f.a.1,f.a.2)∈_ at ha
    change (f.b.1,f.b.2)∈_ at hb
    rw [src] at ha; rw [tgt] at hb
    exact ⟨f,hf,id,(P.entry _ _).1 ha,(P.entry _ _).1 hb⟩
  intro e f ne s t hs hs' ht ht' hx hy
  obtain ⟨u,hu,uid,u1,u2⟩ := locate e
  obtain ⟨v,hv,vid,v1,v2⟩ := locate f
  apply plane u hu v hv (fun eq => ne (Fin.ext (uid.symm.trans (eq.trans vid)))) s t ⟨hs,hs'⟩ ⟨ht,ht'⟩
  · simpa only [atX,u1,u2,v1,v2,drawing] using hx
  · simpa only [atY,u1,u2,v1,v2,drawing] using hy

end MostLikelyDelaunay.GridDiskPacked.Pieces
