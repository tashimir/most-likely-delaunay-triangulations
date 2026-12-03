-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PathFold
import MostLikelyDelaunay.PathExpand

namespace MostLikelyDelaunay.PathPoint
open WordMachine CompilePair CompileLists Fold
open PlaneEmbeddingForest PlaneEmbeddingInput GridForest VertexContour
open CompileUnary (tally)
open EmptyMachine (fixed fixed_ok)
open PrecisionWords (mk mk_ok cat cat_ok recWord rec_ok)
open ForestFromEdges (vertex)
open ForestWalkCore (edge)
open PathRoute (rootTour rootRoute root_fold)
open TMRegisterScan (record)

def environment (P : Component n) := pairWord (tally n) (piece P)
private def dim := thenDo (side true) (side true)
private def group := thenDo (side true) (side false)
private def part (b : Bool) := thenDo group (side b)
private def artificial := recWord (cat (fixed [true]) dim)
private def loop := cat artificial (cat (part true) (cat artificial (cat (part false) artificial)))
private def key := cat (fixed [false]) (side false)
def walked := thenDo (mk key loop) PathFold.machine
private def ctx := thenDo walked (side false)
private def passed := thenDo ctx (side true)
private def pile := thenDo ctx (side false)
private def unpacked := thenDo pile FoldReverse.machine
private def encoded := thenDo (mk (cat (fixed [true]) dim) unpacked) PathExpand.machine

def machine := CompileSelect.choose passed (recWord encoded) (fixed [])

private theorem dims (P : Component n) (u : Word) :
    (execute dim (pairWord (environment P) u) []).val=tally n := by
  simp only [dim,thenDo,Compose.exact_result,environment,halves,ite_true]

theorem exact_tour (P : Component n) (u : Word) :
    (execute loop (pairWord (environment P) u) []).val=pack id (rootTour P) := by
  have part_ok (b : Bool) : (execute (part b) (pairWord (environment P) u) []).val=if b then branch P.1 else branch P.2 := by
    simp only [part,group,thenDo,Compose.exact_result,environment,piece,halves,ite_true,Bool.false_eq_true,ite_false]
  simp only [loop,cat_ok,artificial,rec_ok,fixed_ok,dims,part_ok,ite_true,Bool.false_eq_true,ite_false,
    rootTour,List.cons_append,List.nil_append,branch]
  simp [pack,List.append_assoc]

private theorem walked_ok (P : Component n) (d : Port n) (h : (PlaneEmbeddingSplice.nodes P).Nodup) :
    (execute walked (pairWord (environment P) (edge vertex d)) []).val=
    PathScan.acc (PathRoute.result (tip d) [] ((point P d).map (rootRoute P))) := by
  rw [walked,thenDo,Compose.exact_result,mk_ok,key,cat_ok,fixed_ok,halves,exact_tour]
  change (execute PathFold.machine (pairWord (tip d) (pack id (rootTour P))) []).val=_
  rw [PathFold.fold,root_fold P d h]

theorem exact_point (P : Component n) (d : Port n) (h : (PlaneEmbeddingSplice.nodes P).Nodup) :
    (execute machine (pairWord (environment P) (edge vertex d)) []).val=
    pack (ParityPaths.path (rooted P)) (point P d).toList := by
  let x:=pairWord (environment P) (edge vertex d)
  have c:=walked_ok P d h
  change (execute walked x []).val=_ at c
  cases e:point P d with
  | none=>
    have s : (execute walked x []).val=PathScan.acc (tip d,false,[]) := by simpa only [e,Option.map_none,PathRoute.result] using c
    have f : (execute passed x []).val=[false] := by
      simp only [passed,ctx,thenDo,Compose.exact_result,s,PathScan.acc,halves,ite_true,Bool.false_eq_true,ite_false]
    change (execute machine x []).val=_
    rw [machine,CompileSelect.selected _ _ _ x false f,ite_eq_right (by decide),fixed_ok]
    rfl
  | some i=>
    let r:=rootRoute P i
    have s : (execute walked x []).val=PathScan.acc (tip d,true,r.reverse) := by
      simpa only [e,Option.map_some,PathRoute.result,List.append_nil] using c
    have f : (execute passed x []).val=[true] := by
      simp only [passed,ctx,thenDo,Compose.exact_result,s,PathScan.acc,halves,ite_true,Bool.false_eq_true,ite_false]
    have y : (execute pile x []).val=pack id r.reverse := by
      simp only [pile,ctx,thenDo,Compose.exact_result,s,PathScan.acc,halves,Bool.false_eq_true,ite_false]
    have ut : (execute dim x []).val=tally n:=dims P _
    change (execute machine x []).val=_
    rw [machine,CompileSelect.selected _ _ _ x true f,ite_eq_left rfl,rec_ok,encoded,thenDo,
      Compose.exact_result,mk_ok,cat_ok,fixed_ok,ut,unpacked,thenDo,
      Compose.exact_result,y,FoldReverse.exact_reverse,List.reverse_reverse]
    change record (execute PathExpand.machine (pairWord (tally (n+1)) (pack id r)) []).val=_
    rw [PathExpand.exact_expand,PathExpand.at_root P i]
    simp [pack]

end MostLikelyDelaunay.PathPoint
