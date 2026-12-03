-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RotationCircuits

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

theorem one (P : Component n) (x : Row (n+1)) (h:(nodes P).Nodup) (y : Local n) (hy:y∈records P) :
    (execute item (pairWord (env P x) (vertex y.name)) []).val=row (made x y) := by
  let w:=pairWord (env P x) (vertex y.name)
  have g : adjacent.val w=pack tally [y.left,y.right,y.parent] := by
    simp only [adjacent,w,env,Wire.R,Wire.L,val_apply,val_side,val_pair,val_input,proj,Bool.false_eq_true,
      ite_false,ite_true,RotationScan.successors,all_neighbours P h y hy]
  change adjacent.val w=pairWord (tally y.left) (pairWord (tally y.right) (pairWord (tally y.parent) [])) at g
  have f : (execute flip.machine w []).val=flag (readBit _ x y.name.castSucc) := by
    rw [flip.correct]
    simp only [flip,w,env,Wire.R,Wire.L,val_apply,val_pair,val_side,val_input,proj,Bool.false_eq_true,
      ite_false,ite_true,vertex,RotationBit.at_index,flag]
    exact congrArg (fun b=>[b]) (RotationBit.read_wire _ x y.name.castSucc)
  change (execute item w []).val=_
  rw [item,CompileSelect.selected _ _ _ w _ f]
  cases bit:readBit _ x y.name.castSucc <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,Wire.correct,rowspec,val_pair,Wire.L,Wire.R,val_side,
      empty,val_apply,fixed_ok,g,val_input,w,proj,made,bit]
  all_goals rfl

end MostLikelyDelaunay.Rotation
