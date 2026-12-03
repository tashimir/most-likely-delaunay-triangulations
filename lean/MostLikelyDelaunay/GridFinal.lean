-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridLocal
import MostLikelyDelaunay.Rotations
import MostLikelyDelaunay.Packed
import MostLikelyDelaunay.Components
import MostLikelyDelaunay.GridDiskTotal
import MostLikelyDelaunay.GridSparseTableBits

namespace MostLikelyDelaunay.GridFinal
open GridForest PlaneEmbeddingForest GridEdgeListProducer GridDiskPacked BitGridInputEmbedding
open WordMachine BuildCircuit
open CompileLists (pack)
open CompilePair (pairWord)
open CompileUnary (tally)
open GridComponentSeparation (Table)
open PackedBase (table bank coord)

def flipsToGrid := ((input.L.pair (input.R.apply Rotation.machine)).apply GridLocal.machine).machine

theorem from_flips (P : Component n) (x : PlaneEmbeddingXor.Row (n+1))
    (h : (PlaneEmbeddingSplice.nodes P).Nodup) (d : Arc)
    (hd : (arcRows (PlaneEmbeddingProducer.output x P)).head?=some d)
    (M : GridDiskStars.Mesh ℕ)
    (D : let c:=collar n (PlaneEmbeddingProducer.output x P) d
         GridDiskPeel.Disk d.1 d.2 c.2.1 c.1 [d.1,c.2.2,d.2] M) :
    ∃ c, component n (PlaneEmbeddingProducer.output x P)=some c ∧
      (execute flipsToGrid (pairWord (tally n) (pairWord (VertexContour.piece P)
        (EliminationRows.wire (n+1) x))) []).val=table c := by
  obtain ⟨c,hc,run⟩:=GridLocal.from_rotation n _ d hd M D
  refine ⟨c,hc,?_⟩
  rw [flipsToGrid,Wire.correct]
  simp only [val_apply,val_pair,Wire.L,Wire.R,val_side,val_input,proj,Bool.false_eq_true,ite_false,ite_true,
    Rotation.exact_output P x h]
  exact run

private def perRoot := (((input.R.L.apply Dimension.machine).pair
  (input.apply Rotations.machine)).apply GridLocal.machine).machine

private def componentAt (es : Edges (Fin n)) (v : Fin n) : Option Table :=
  (GridEdgeListProducer.rotation es v).bind (component n)

private theorem root_ok (es : Edges (Fin n)) (v : Fin n) (deg : ∀ u,(atVertex es u).length=3)
    (simplicity : (darts es).Nodup) (planar : Spherical es v) :
    ∃ c,componentAt es v=some c ∧ (execute perRoot (RotationAssembly.word es v) []).val=table c := by
  obtain ⟨rs,hr,d,hd,K,D,_,_⟩:=GridRecoveredInputDisk.input_disk_original es v deg simplicity planar
  obtain ⟨c,hc,run⟩:=GridLocal.from_rotation n rs d hd K D
  refine ⟨c,by simp [componentAt,hr,hc],?_⟩
  rw [perRoot,Wire.correct,val_apply,val_pair,val_apply,val_apply,val_input,Rotations.computed es v deg rs hr]
  have sz : input.R.L.val (RotationAssembly.word es v)=ForestWalk.tape ForestFromEdges.vertex es := by
    simp only [RotationAssembly.word,Wire.L,Wire.R,val_side,val_input,proj,Bool.false_eq_true,ite_false,ite_true]
  rw [sz,Dimension.vertices es deg]
  exact run

private theorem gather {α β : Type} (f : α→Option β) (g : α→β) (xs : List α)
    (h : ∀ x∈xs,f x=some (g x)) : xs.mapM f=some (xs.map g) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [List.mapM_cons,h x (by simp),ih (fun t ht=>h t (by simp [ht]))]
    rfl

def fromForest := (((input.L.apply Dimension.machine).pair
  (input.apply (Components.machine perRoot))).apply Packed.machine).machine

theorem forest_grid (es : Edges (Fin n)) (deg : ∀ u,(atVertex es u).length=3)
    (simplicity : (darts es).Nodup) (planar : ∀ v∈roots es,Spherical es v) :
    ∃ out : Output es,compute es=some out ∧
      (execute fromForest (FromEdges.dataWord es) []).val=
        pack coord (List.ofFn fun v=>(out.grid.x v,out.grid.y v)) := by
  obtain ⟨out,total⟩:=GridDiskPacked.total es deg simplicity planar
  let value:=fun v=>(componentAt es v).getD []
  have someTable (v) (hv : v∈roots es) : componentAt es v=some (value v) := by
    obtain ⟨c,h,_⟩:=root_ok es v deg simplicity (planar v hv)
    simp only [value,h,Option.getD_some]
  have runs (v) (hv : v∈roots es) : (execute perRoot (RotationAssembly.word es v) []).val=table (value v) := by
    obtain ⟨c,h,run⟩:=root_ok es v deg simplicity (planar v hv)
    simpa only [value,h,Option.getD_some] using run
  refine ⟨out,total,?_⟩
  have all:=Components.each perRoot es deg (fun v=>table (value v)) runs
  have b : pack (fun v=>table (value v)) (roots es)=bank ((roots es).map value) := by
    simp [bank,pack,List.flatMap_map,Function.comp_def]
  have sz : input.L.val (FromEdges.dataWord es)=ForestWalk.tape ForestFromEdges.vertex es :=
    proj true _ _
  rw [fromForest,Wire.correct,val_apply,val_pair,val_apply,sz,Dimension.vertices es deg,
    val_apply,val_input,all,b]
  exact Packed.positions es _ _ (gather _ value _ someTable) (GridSparseTableBits.positions_exact total)

def machine := Compose.machine FromEdges.data fromForest

theorem from_edges (raw : List Arc) (k : ℕ)
    (cubic : ∀ u∈GridSparseLabels.names raw,((raw++raw.map Prod.swap).filter (fun e=>e.1==u)).length=3)
    (simple : (raw++raw.map Prod.swap).Nodup)
    (planar : ∀ v∈roots (GridSparseLabels.encoded raw),Spherical (GridSparseLabels.encoded raw) v) :
    ∃ out : Output (GridSparseLabels.encoded raw),compute (GridSparseLabels.encoded raw)=some out ∧
      (execute machine (ClassesEncoding.encode raw k) []).val=
        pack coord (List.ofFn fun v=>(out.grid.x v,out.grid.y v)) := by
  obtain ⟨out,h,hw⟩:=forest_grid _ (GridSparseLabels.input_degree raw cubic) (GridSparseLabels.input_simple raw simple) planar
  exact ⟨out,h,by rw [machine,Compose.exact_result,FromEdges.canonical_data];exact hw⟩

theorem bit_polynomial : ∃ C d : ℕ,∀ w : Word,
    (execute machine w []).val.length+(execute machine w []).cost≤C*(w.length+1)^d := by
  obtain ⟨C,d,h⟩:=WordMachine.cost machine
  exact ⟨C,d,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.GridFinal
