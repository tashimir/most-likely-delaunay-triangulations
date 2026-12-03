-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPackedDrawing

namespace MostLikelyDelaunay.GridDiskPacked
open GridEdgeListProducer GridComponentSeparation PlaneLayoutGrid PlaneEmbeddingForest PlaneEmbeddingInput
open PlaneEmbeddingChords PlaneEmbeddingTree PlaneEmbeddingSplice PlaneEmbeddingXor

def roots (es : List (Port n)) := (List.finRange n).filter fun v => decide (key es v=v)

private theorem map_option {α β : Type} (xs : List α) (f : α → Option β) (g : α→β)
    (value : ∀ a∈xs,f a=some (g a)) : xs.mapM f=some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons,List.map_cons,value a List.mem_cons_self,ih (fun x hx => value x (.tail _ hx))]
    rfl

theorem positions_value (es : List (Port n)) (localRows : Fin n→Table)
    (produced : ∀ v∈roots es,∃ rs,rotation es v=some rs ∧ component n rs=some (localRows v))
    (P : Pieces es.get ((roots es).map localRows)) :
    positions es=some (List.ofFn P.point) := by
  let run (v : Fin n) : Option Table := do let rs ← rotation es v; component n rs
  have bs : (roots es).mapM run=some ((roots es).map localRows) := by
    apply map_option
    intro v hv; obtain ⟨rs,rot,tbl⟩ := produced v hv; simp [run,rot,tbl]
  change ((roots es).mapM run).bind (fun cs => (List.finRange n).mapM fun v => (combine cs 0).lookup v.val)=_
  rw [bs]
  dsimp only [Option.bind]
  have mapped := map_option (List.finRange n) _ P.point (fun v _ => P.lookup v)
  simpa only [←List.ofFn_eq_map] using mapped

theorem compute_succeeds (es : List (Port n)) (localRows : Fin n→Table)
    (produced : ∀ v∈roots es,∃ rs,rotation es v=some rs ∧ component n rs=some (localRows v))
    (P : Pieces es.get ((roots es).map localRows)) :
    ∃ out : Output es,compute es=some out ∧
      ∀ v : Fin n,(out.grid.x v,out.grid.y v)=P.point v := by
  have found := positions_value es localRows produced P
  have len : (List.ofFn P.point).length=n := List.length_ofFn
  have dist : (List.ofFn P.point).Nodup := List.nodup_ofFn.mpr P.points_injective
  have loops (e) (he : e∈es) : e.1≠e.2 := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he; exact P.noLoop i
  have val (v : Fin n) : (List.ofFn P.point).get (v.cast len.symm)=P.point v := by simp
  unfold compute
  rw [found]
  dsimp only [Bind.bind,Option.bind]
  split <;> try contradiction
  split
  next accepted =>
    exact ⟨_,rfl,fun v => by simpa only using val v⟩
  next failed =>
    apply False.elim (failed _)
    apply (GridDrawingCheck.exact_check _).2
    intro e f ne s t hs hs' ht ht' hx hy
    apply P.drawing_ok e f ne s t hs hs' ht ht'
    · change mix ((List.ofFn P.point).get ((es.get e).1.cast len.symm)).1
        ((List.ofFn P.point).get ((es.get e).2.cast len.symm)).1 s =
        mix ((List.ofFn P.point).get ((es.get f).1.cast len.symm)).1
        ((List.ofFn P.point).get ((es.get f).2.cast len.symm)).1 t at hx
      simpa only [val,Pieces.drawing] using hx
    · change mix ((List.ofFn P.point).get ((es.get e).1.cast len.symm)).2
        ((List.ofFn P.point).get ((es.get e).2.cast len.symm)).2 s =
        mix ((List.ofFn P.point).get ((es.get f).1.cast len.symm)).2
        ((List.ofFn P.point).get ((es.get f).2.cast len.symm)).2 t at hy
      simpa only [val,Pieces.drawing] using hy

end MostLikelyDelaunay.GridDiskPacked
