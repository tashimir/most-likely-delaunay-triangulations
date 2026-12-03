-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.GridRecoveredInputShell
import MostLikelyDelaunay.GridDiskComponentDrawing

namespace MostLikelyDelaunay.GridRecoveredComponentGeometry
open GridForest GridEdgeListProducer PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingPorts
  BitGridInputEmbedding GridDiskPeel GridDiskStars PlaneLayoutGrid

structure Geometry {n : ℕ} (es : Edges (Fin n)) (v : Fin n) (rows : List (ℕ × Coord)) where
  point : Fin n → Coord
  row : ∀ w : Fin n,∀ p,(w.val,p)∈rows ↔ key es w=key es v ∧ p=point w
  distinct : ∀ u w,key es u=key es v → key es w=key es v → point u=point w → u=w
  plane : ∀ e f : Fin es.length, e≠f → key es (es.get e).1=key es v →
    key es (es.get f).1=key es v → ∀ s t : ℚ,0≤s → s≤1 → 0≤t → t≤1 →
    mix (point (es.get e).1).1 (point (es.get e).2).1 s =
      mix (point (es.get f).1).1 (point (es.get f).2).1 t →
    mix (point (es.get e).1).2 (point (es.get e).2).2 s =
      mix (point (es.get f).1).2 (point (es.get f).2).2 t →
    (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)

private theorem reverse_free {es : Edges (Fin n)} (simple : (darts es).Nodup)
    {i j : Fin es.length} : es.get i ≠ (es.get j).swap := by
  intro eq
  exact (List.nodup_append.mp simple).2.2 _ (List.get_mem es i) _
    (List.mem_map.mpr ⟨_,List.get_mem es j,rfl⟩) eq

theorem from_edges {n : ℕ} (es : Edges (Fin n)) (v : Fin n)
    (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup) (planar : Spherical es v) :
    ∃ rs, GridEdgeListProducer.rotation es v=some rs ∧ ∃ rows,component n rs=some rows ∧
      Nonempty (Geometry es v rows) := by
  classical
  obtain ⟨rs,rot,s,first,K,D,labels,oldEdges⟩ :=
    GridRecoveredInputDisk.input_disk_original es v degree simple planar
  let built := collar n rs s
  let active := built.1
  let L := {i : Fin es.length // key es (es.get i).1=key es v}
  let num : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  let ends (i : Fin (Fintype.card L)) := es.get (num i).val
  have owner (i) : key es (ends i).1=key es v := (num i).property
  have same (i) : key es (ends i).1=key es (ends i).2 :=
    BitGridInputFaceReach.dart_key es _ (List.mem_append_left _ (List.get_mem es _))
  let idx (w : Fin n) (h : key es w=key es v) : Fin active.length :=
    ⟨active.idxOf w.val,List.idxOf_lt_length_iff.mpr ((labels _).2 h)⟩
  have idAt (w : Fin n) (h : key es w=key es v) : active.get (idx w h)=w.val := List.idxOf_get _
  let g (i : Fin (Fintype.card L)) := (idx (ends i).1 (owner i),
    idx (ends i).2 ((same i).symm.trans (owner i)))
  have readL (i) : active.get (g i).1=(ends i).1.val := idAt _ (owner i)
  have readR (i) : active.get (g i).2=(ends i).2.val := idAt _ ((same i).symm.trans (owner i))
  have ge (i) : graph K.edges (active.get (g i).1) (active.get (g i).2) := by
    rw [readL,readR]
    exact oldEdges _ (List.get_mem es _) (owner i)
  have loopless (i) : (g i).1≠(g i).2 := by
    intro h
    have hit : (ends i).1=(ends i).2 := Fin.ext ((readL i).symm.trans ((congrArg active.get h).trans (readR i)))
    exact reverse_free simple (i:=(num i).val) (j:=(num i).val) (Prod.ext hit hit.symm)
  have unique (i j) (ne : i≠j) : g i≠g j ∧ g i≠(g j).swap := by
    constructor
    · intro h
      have hl := congrArg (fun z : Fin active.length×Fin active.length => active.get z.1) h
      have hr := congrArg (fun z : Fin active.length×Fin active.length => active.get z.2) h
      have e : ends i=ends j := Prod.ext (Fin.ext ((readL i).symm.trans (hl.trans (readL j))))
        (Fin.ext ((readR i).symm.trans (hr.trans (readR j))))
      exact ne (num.injective (Subtype.ext ((List.nodup_append.mp simple).1.get_inj_iff.mp e)))
    · intro h
      have hl := congrArg (fun z : Fin active.length×Fin active.length => active.get z.1) h
      have hr := congrArg (fun z : Fin active.length×Fin active.length => active.get z.2) h
      apply reverse_free simple (i:=(num i).val) (j:=(num j).val)
      exact Prod.ext (Fin.ext ((readL i).symm.trans (hl.trans (readR j))))
        (Fin.ext ((readR i).symm.trans (hr.trans (readL j))))
  obtain ⟨rows,rank,exec,check,row,_⟩ := GridDiskLabelTape.component_drawing (n:=n) rs s first active
    built.2.1 built.2.2 rfl (disk_noncrossing s.1 s.2 built.2.1) D g ge loopless unique
  let pt (w : Fin n) : Coord := if h : key es w=key es v then
    (rank.coord (idx w h) 0,rank.coord (idx w h) 1) else (0,0)
  have xy (w : Fin n) (h : key es w=key es v) :
      pt w=(rank.coord (idx w h) 0,rank.coord (idx w h) 1) := by simp [pt,h]
  refine ⟨rs,rot,rows,exec,⟨⟨pt,?_,?_,?_⟩⟩⟩
  · intro w p
    rw [row]
    constructor
    · rintro ⟨_,i,hw,pos⟩
      have ok := (labels w).1 (hw ▸ List.get_mem active i)
      have eq := D.labels.get_inj_iff.mp (hw.trans (idAt w ok).symm)
      exact ⟨ok,pos.symm.trans (eq ▸ (xy w ok).symm)⟩
    · rintro ⟨ok,rfl⟩
      exact ⟨w.isLt,idx w ok,idAt w ok,(xy w ok).symm⟩
  · intro u w hu hw h
    rw [xy u hu,xy w hw] at h
    exact Fin.ext ((idAt u hu).symm.trans ((congrArg active.get (rank.distinct h)).trans (idAt w hw)))
  · intro e f ne he hf t u t0 t1 u0 u1 xeq yeq
    let i := num.symm ⟨e,he⟩
    let j := num.symm ⟨f,hf⟩
    have ei : ends i=es.get e := congrArg (fun l : L => es.get l.val) (num.apply_symm_apply ⟨e,he⟩)
    have fj : ends j=es.get f := congrArg (fun l : L => es.get l.val) (num.apply_symm_apply ⟨f,hf⟩)
    have diff : i≠j := fun h => ne (congrArg Subtype.val (num.symm.injective h))
    have xl (k) : pt (ends k).1=(rank.coord (g k).1 0,rank.coord (g k).1 1) := xy _ (owner k)
    have xr (k) : pt (ends k).2=(rank.coord (g k).2 0,rank.coord (g k).2 1) := xy _ ((same k).symm.trans (owner k))
    rw [←ei,←fj,xl,xl,xr,xr] at xeq yeq
    exact (GridDrawingCheck.exact_check _).1 check i j diff t u t0 t1 u0 u1 xeq yeq

end MostLikelyDelaunay.GridRecoveredComponentGeometry
