-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.GridSparseLabels
import MostLikelyDelaunay.GridRecoveredComponentGeometry

namespace MostLikelyDelaunay.GridSparseLabels
open GridEdgeListProducer PlaneEmbeddingForest PlaneLayoutGrid BitGridInputEmbedding

theorem directed_names (raw : List Arc) :
    (darts (encoded raw)).map (decode raw)=raw++raw.map Prod.swap := by
  rw [darts,List.map_append,restores]
  apply congrArg (raw ++ ·)
  have mapped := congrArg (List.map Prod.swap) (restores raw)
  have swap (e : Port (names raw).length) : decode raw e.swap=(decode raw e).swap := by cases e; rfl
  simpa only [List.map_map,Function.comp_def,swap] using mapped

theorem input_simple (raw : List Arc) (h : (raw++raw.map Prod.swap).Nodup) :
    (darts (encoded raw)).Nodup := by
  have all : ((darts (encoded raw)).map (decode raw)).Nodup := directed_names raw ▸ h
  exact List.Nodup.of_map _ all

theorem input_degree (raw : List Arc)
    (cubic : ∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3)
    (i : Fin (names raw).length) : (atVertex (encoded raw) i).length=3 := by
  have counts (ds : List (Port (names raw).length)) :
      ((ds.map (decode raw)).filter (fun e => e.1==(names raw).get i)).length=
        (ds.filter (fun e => e.1==i)).length := by
    induction ds with
    | nil => rfl
    | cons p ps ih =>
      have eq : ((decode raw p).1==(names raw).get i)=(p.1==i) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact (compact raw).1.get_inj_iff
      simp only [List.map_cons,List.filter_cons,eq]
      split <;> simpa only [List.length_cons,Nat.add_left_inj] using ih
  specialize counts (darts (encoded raw))
  rw [directed_names] at counts
  exact counts.symm.trans (cubic _ (List.get_mem _ _))

theorem coordinates {raw : List Arc} {out : Output (encoded raw)}
    (done : compute (encoded raw)=some out) :
    ∃ table,fromLabelledEdges raw=some table ∧ (table.map Prod.fst)=names raw ∧
      table.length≤2*raw.length ∧
      (∀ i : Fin (names raw).length,table.lookup ((names raw).get i)=some (out.grid.x i,out.grid.y i)) ∧
      (encoded raw).map (decode raw)=raw ∧ out.grid.g=(encoded raw).get ∧ meetsOnlyAtEnds out.grid ∧
      ∀ i,out.grid.x i<2^(30*raw.length+4) ∧ out.grid.y i<2^(30*raw.length+4) := by
  let row (i : Fin (names raw).length) := ((names raw).get i,out.grid.x i,out.grid.y i)
  let table := List.ofFn row
  have keys : table.map Prod.fst=names raw := by
    simp [table,List.map_ofFn,row,Function.comp_def]
  have read (i) : table.lookup ((names raw).get i)=some (out.grid.x i,out.grid.y i) := by
    have hit : row i∈table := List.mem_ofFn.mpr ⟨i,rfl⟩
    cases eq : table.lookup ((names raw).get i) with
    | none =>
      have no := (List.lookup_eq_none_iff.mp eq) _ hit
      simp [row] at no
    | some value =>
      obtain ⟨pre,post,cut,_⟩ := List.lookup_eq_some_iff.mp eq
      have yes : ((names raw).get i,value)∈table := by rw [cut]; simp
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp yes
      have ji := (compact raw).1.get_inj_iff.mp (congrArg Prod.fst hj)
      subst j
      exact congrArg some (congrArg Prod.snd hj).symm
  refine ⟨table,by simp [fromLabelledEdges,done,table,row],keys,by simpa [table] using (compact raw).2,
    read,restores _,out.labels,out.planar,?_⟩
  intro i
  have cover := (compact raw).2
  have width := Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 15*(names raw).length+4≤30*raw.length+4)
  obtain ⟨x,y⟩ := compute_width _ _ done i
  exact ⟨x.trans_le width,y.trans_le width⟩

end MostLikelyDelaunay.GridSparseLabels
