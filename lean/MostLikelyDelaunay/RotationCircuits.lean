-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RotationScan
import MostLikelyDelaunay.RotationKeys
import MostLikelyDelaunay.RotationBit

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

def head_key := (input.L.L.L).apply RotationScan.peerM
def circle := input.L.apply ContourJoin.circle
def boundTour := circle.pair head_key
def environment := boundTour.pair input.R

theorem packed (P : Component n) :
    pack token (contour P)=pack id (VertexContour.tour P.1++VertexContour.tour P.2) := by
  rw [contour,←tour_eq,←tour_eq,←List.map_append]
  simp [pack,List.flatMap_map,Function.comp_def]

theorem labels (b : RotationModel.Tree n) :
    (execute RotationScan.peerM (BuildCircuit.part true (VertexContour.branch b)) []).val=tally (peer b) := by
  cases b with
  | tip e=>
    have m : BuildCircuit.part true (VertexContour.branch (.tip e))=token (.inl e) := proj true _ []
    rw [m,RotationScan.peer_ok];rfl
  | node v l r=>
    have m : BuildCircuit.part true (VertexContour.branch (.node v l r))=token (.inr v) := proj true _ _
    rw [m,RotationScan.peer_ok];rfl

def env (P : Component n) (x : Row (n+1)) := pairWord
  (pairWord (pack token (contour P)) (tally (peer P.1))) (wire (n+1) x)

theorem context (P : Component n) (x : Row (n+1)) :
    environment.val (pairWord (VertexContour.piece P) (wire (n+1) x))=env P x := by
  simp only [environment,boundTour,head_key,circle,val_pair,val_apply,Wire.L,Wire.R,val_side,val_input,proj,
    ite_true,Bool.false_eq_true,ite_false,ContourJoin.circle_ok,env,packed]
  rw [VertexContour.piece,proj,ite_eq_left rfl,labels]

def adjacent := (input.R.pair input.L.L).apply RotationScan.machine
def flip := (input.L.R.pair input.R).apply RotationBit.machine
def empty : Wire := input.apply (fixed [])
def rowspec (rev : Bool) : Wire :=
  let p:=adjacent.R.R.L
  let l:=adjacent.L
  let r:=adjacent.R.L
  if rev then input.R.pair (p.pair (r.pair (l.pair empty)))
  else input.R.pair (p.pair (l.pair (r.pair empty)))
def item := CompileSelect.choose flip.machine (rowspec true).machine (rowspec false).machine

end MostLikelyDelaunay.Rotation
