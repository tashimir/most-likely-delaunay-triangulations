-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RotationRow

namespace MostLikelyDelaunay.Rotation
open PlaneEmbeddingForest PlaneEmbeddingSplice PlaneEmbeddingXor GridEdgeListProducer
open PlaneEmbeddingTree (readBit)
open RotationModel RotationSemantics BuildCircuit WordMachine
open ForestFromEdges (vertex)
open CompileLists (pack)
open CompilePair (pairWord)
open CompileUnary (tally flag)
open EliminationRows (wire)
open Fold (thenDo)
open PrecisionWords (mk mk_ok)
open EmptyMachine (fixed fixed_ok)

def machine := (environment.pair (circle.apply RotationKeys.machine)).apply (MapEnv.machine item) |>.machine

theorem exact_output (P : Component n) (x : Row (n+1)) (h : (nodes P).Nodup) :
    (execute machine (pairWord (VertexContour.piece P) (wire (n+1) x)) []).val=
      encoding (PlaneEmbeddingProducer.output x P) := by
  rw [machine,Wire.correct,val_apply,val_pair,context]
  simp only [circle,val_apply,Wire.L,val_side,val_input,proj,ite_true,ContourJoin.circle_ok]
  rw [←packed,RotationKeys.keys P h]
  conv_rhs => rw [←rows_eq P x]
  let rs:=records P
  let rows:=rs.attach
  have encode_map {α : Type} (f : Local n→α) (enc : α→Word) :
      pack (fun v : {v // v∈rs}=>enc (f v.val)) rows=pack enc (rs.map f) := by
    change (rows.flatMap (fun v=>TMRegisterScan.record (enc (f v.val))))=_
    rw [←List.flatMap_map (g:=fun v=>TMRegisterScan.record (enc (f v)))]
    simp [rows,pack,List.flatMap_map,Function.comp_def]
  have m:=MapEnv.exact_map (fun (_:Unit)=>env P x)
    (fun v : {v // v∈rs}=>vertex v.val.name) (fun v : {v // v∈rs}=>row (made x v.val))
    (fun _ v=>v) item (fun _ v=>one P x h v.val v.property) () rows
  have hm : (execute (MapEnv.machine item) (pairWord (env P x)
      (pack (fun v : {v // v∈rs}=>vertex v.val.name) rows)) []).val=
      pack (fun v : {v // v∈rs}=>row (made x v.val)) rows := by simpa using m
  exact (congrArg (fun word=>(execute (MapEnv.machine item) (pairWord (env P x) word) []).val)
    (encode_map Local.name vertex).symm).trans (hm.trans (encode_map (made x) row))

theorem exact_rows (P : Component n) (x : Row (n+1)) (h : (nodes P).Nodup) :
    (execute machine (pairWord (VertexContour.piece P) (wire (n+1) x)) []).val=
      encoding (PlaneEmbeddingRotationBits.outputRows P x).val := by
  rw [exact_output P x h,PlaneEmbeddingRotationBits.output_value]

theorem bit_polynomial : ∃ C d : ℕ,∀ w : Word,
    (execute machine w []).val.length+(execute machine w []).cost≤C*(w.length+1)^d := by
  obtain ⟨C,d,h⟩:=WordMachine.cost machine
  exact ⟨C,d,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.Rotation
