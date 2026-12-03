-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GridLocal
import MostLikelyDelaunay.RotationModel
import MostLikelyDelaunay.Packed
import MostLikelyDelaunay.GridDiskTotal
import MostLikelyDelaunay.GridSparseTableBits

namespace MostLikelyDelaunay.OrderedGrid
open GridForest PlaneEmbeddingForest GridEdgeListProducer GridDiskPacked BitGridInputEmbedding
open WordMachine BuildCircuit
open CompileLists (pack)
open CompilePair (pairWord)
open CompileUnary (tally)
open GridComponentSeparation (Table)
open PackedBase (table bank coord)

def draw := input.R.pair ((input.L.pair (input.apply
  (MapEnv.machine GridLocal.machine))).apply Packed.machine)

private def order (es : Edges (Fin n)) (v : Fin n) := (GridEdgeListProducer.rotation es v).getD []
private def localTable (es : Edges (Fin n)) (v : Fin n) := (component n (order es v)).getD []

private theorem at_root (es : Edges (Fin n)) (v : Fin n) (deg : ∀ u,(atVertex es u).length=3)
    (simplicity : (darts es).Nodup) (planar : Spherical es v) :
    ((GridEdgeListProducer.rotation es v).bind (component n))=some (localTable es v) ∧
    (execute GridLocal.machine (pairWord (tally n) (RotationModel.encoding (order es v))) []).val=
      table (localTable es v) := by
  obtain ⟨rs,hr,d,hd,M,D,_,_⟩:=GridRecoveredInputDisk.input_disk_original es v deg simplicity planar
  obtain ⟨c,hc,run⟩:=GridLocal.from_rotation n rs d hd M D
  have repr : LayoutCode.enc (n,rs)=pairWord (tally n) (RotationModel.encoding rs) := rfl
  rw [repr] at run
  simpa only [localTable,order,hr,Option.getD_some,Option.bind_some,hc] using And.intro (rfl : some c=some c) run

private theorem gather {α β : Type} (f : α→Option β) (g : α→β) (xs : List α)
    (h : ∀ x∈xs,f x=some (g x)) : xs.mapM f=some (xs.map g) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [List.mapM_cons,h x (by simp),ih (fun t ht=>h t (by simp [ht]))]
    rfl

private theorem assemble (xs : List α) (f : α→Word) (g : α→Table)
    (hw : ∀ v∈xs, f v=table (g v)) : pack f xs=bank (xs.map g) := by
  unfold bank pack
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro v hv
  exact congrArg TMRegisterScan.record (hw v hv)

theorem canonical (es : Edges (Fin n)) (deg : ∀ u,(atVertex es u).length=3)
    (simplicity : (darts es).Nodup) (planar : ∀ v∈roots es,Spherical es v) :
    ∃ out : Output es, compute es=some out ∧
      (execute draw.machine (pairWord (tally n) (pack (fun v=>
        RotationModel.encoding ((GridEdgeListProducer.rotation es v).getD [])) (roots es))) []).val=
      pairWord (pack (fun v=>RotationModel.encoding ((GridEdgeListProducer.rotation es v).getD [])) (roots es))
        (pack coord (List.ofFn fun v=>(out.grid.x v,out.grid.y v))) := by
  obtain ⟨out,good⟩:=GridDiskPacked.total es deg simplicity planar
  let orders (v : Fin n):=RotationModel.encoding (order es v)
  let output (v : Fin n):=(execute GridLocal.machine (pairWord (tally n) (orders v)) []).val
  have each:=MapEnv.exact_map (fun (_:Unit)=>tally n) orders output (fun _ v=>v)
    GridLocal.machine (fun _ _=>rfl) () (roots es)
  change (execute (MapEnv.machine GridLocal.machine) (pairWord (tally n) (pack orders (roots es))) []).val=
    pack output ((roots es).map id) at each
  rw [List.map_id] at each
  have word (v : Fin n) (hv : v∈roots es) : output v=table (localTable es v) := by
    dsimp only [output,orders]
    exact (at_root es v deg simplicity (planar v hv)).2
  have tables:=assemble (roots es) output (localTable es) word
  rw [tables] at each
  have packed:=Packed.positions es ((roots es).map (localTable es)) _
    (gather _ (localTable es) _ (fun v hv=>(at_root es v deg simplicity (planar v hv)).1))
    (GridSparseTableBits.positions_exact good)
  refine ⟨out,good,?_⟩
  change (execute draw.machine (pairWord (tally n) (pack orders (roots es))) []).val=_
  rw [draw.correct]
  simp only [draw,val_pair,val_apply,Wire.L,Wire.R,val_side,val_input,proj,ite_true,Bool.false_eq_true,ite_false,each,packed]
  rfl

end MostLikelyDelaunay.OrderedGrid
