-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CutMap
import MostLikelyDelaunay.ForestFromEdges

namespace MostLikelyDelaunay.CutIncidence
open WordMachine CompilePair CompileStructural CompileLists
open Fold (side halves thenDo)
open CompileFirst (binary run_binary)
open ForestWalkCore (edge)
open ForestWalk (tape)
open ForestFromEdges (vertex vertex_injective)
open EmptyMachine (fixed fixed_ok)
open PlaneEmbeddingForest GridForest

private def endpoint (b : Bool) := thenDo (side false) (side b)
private def port (forward : Bool) := if forward then side false else binary (endpoint false) (endpoint true) join
private def test (forward : Bool) := binary (side true) (endpoint forward) ForestEquality.machine
def one (forward : Bool) := CompileSelect.choose (test forward) (binary (port forward) (fixed []) join) (fixed [])
def oriented (forward : Bool) (e : Port n) : Port n := if forward then e else e.swap
def incident (forward : Bool) (v : Fin n) (e : Port n) : Option (Port n) :=
  if v=(oriented forward e).1 then some (oriented forward e) else none

theorem one_ok (forward : Bool) (v : Fin n) (e : Port n) :
    (execute (one forward) (pairWord (vertex v) (edge vertex e)) []).val=
      pack (edge vertex) (incident forward v e).toList := by
  let x:=pairWord (vertex v) (edge vertex e)
  have ep (b : Bool) : (execute (endpoint b) x []).val=if b then vertex e.1 else vertex e.2 := by
    rw [endpoint,thenDo,Compose.exact_result,show (execute (side false) x []).val=edge vertex e from halves false ..]
    exact halves b ..
  have ew : (execute (port forward) x []).val=edge vertex (oriented forward e) := by
    cases forward with
    | true=>exact halves false ..
    | false=>simp only [port,Bool.false_eq_true,ite_false,run_binary,ep,ite_true,join_ok];rfl
  have tr : (execute (test forward) x []).val=CompileUnary.flag (decide (v=(oriented forward e).1)) := by
    rw [test,run_binary,show (execute (side true) x []).val=vertex v from halves true ..,ep]
    cases forward <;> simp only [oriented,ite_true,Bool.false_eq_true,ite_false,ForestEquality.exact_eq,
      (vertex_injective n).eq_iff,Prod.fst_swap]
  change (execute (one forward) x []).val=_
  rw [one,CompileSelect.selected _ _ _ _ _ tr]
  by_cases h:v=(oriented forward e).1
  · simp only [h,decide_true,ite_true,run_binary,ew,fixed_ok,join_ok,incident];rfl
  · simp [h,incident,fixed_ok,pack]

def machine := PrecisionWords.cat (CutMap.machine (one true)) (CutMap.machine (one false))

private theorem selected (b : Bool) (v : Fin n) (es : Edges (Fin n)) :
    es.filterMap (incident b v)= (es.map (oriented b)).filter (fun p=>p.1==v) := by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    by_cases h:(oriented b e).1=v
    · simp [incident,h,ih]
    · have ne : ((oriented b e).1==v)=false:=beq_eq_false_iff_ne.mpr h
      simp [incident,Ne.symm h,ne,ih]

theorem exact (v : Fin n) (es : Edges (Fin n)) :
    (execute machine (pairWord (vertex v) (tape vertex es)) []).val=tape vertex (atVertex es v) := by
  rw [machine,PrecisionWords.cat_ok]
  unfold tape
  rw [CutMap.exact_filterMap vertex (edge vertex) (edge vertex) _ _ (one_ok true),
    CutMap.exact_filterMap vertex (edge vertex) (edge vertex) _ _ (one_ok false),←pack_append,
    selected,selected]
  simp [atVertex,darts,show @oriented n true=id from rfl,show @oriented n false=Prod.swap from rfl]

end MostLikelyDelaunay.CutIncidence
