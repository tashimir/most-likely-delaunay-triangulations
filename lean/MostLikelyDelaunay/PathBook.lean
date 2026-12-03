-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PathPoint
import MostLikelyDelaunay.CutMap
import MostLikelyDelaunay.ParityMatrix
import MostLikelyDelaunay.PlaneEmbeddingSize

namespace MostLikelyDelaunay.PathBook
open WordMachine CompileLists CompilePair Fold
open PrecisionWords (mk mk_ok cat cat_ok recWord rec_ok)
open ForestFromEdges (vertex)
open ForestWalk (tape)
open ForestWalkCore (edge)
open PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingTree PlaneEmbeddingSplice GridForest
open ParityPaths (path)
open PathPoint (environment)
open EmptyMachine (fixed fixed_ok)
open CompileUnary (tally)
open TMRegisterScan (record)
open CompileSelect (choose selected)

private def reversePort := mk (thenDo (side false) (side false)) (thenDo (side false) (side true))
private def other := thenDo (mk (side true) reversePort) PathPoint.machine
private def test (p : Machine) := thenDo p (GraphScan.machine PathScan.peek)
private def combined := recWord (cat PathPoint.machine (thenDo other (side true)))
def paired := choose (test PathPoint.machine) (choose (test other) combined (fixed [])) (fixed [])

private theorem reverse_ok (P : Component n) (e : Port n) : (execute reversePort (pairWord (environment P) (edge vertex e)) []).val=edge vertex e.swap := by
  simp only [reversePort,mk_ok,thenDo,Compose.exact_result,halves,Bool.false_eq_true,ite_false,edge,CompileStructural.prod,ite_true]
  rfl

private theorem test_none (p : Machine) (x : Word) (h : (execute p x []).val=[]) :
    (execute (test p) x []).val=[false] := by rw [test,thenDo,Compose.exact_result,h,PathScan.head_ok];rfl

private theorem test_some (p : Machine) (x a : Word) (h : (execute p x []).val=record a) (ha : a≠[]) :
    (execute (test p) x []).val=[true] := by
  rw [test,thenDo,Compose.exact_result,h,PathScan.head_ok]
  cases a with
  | nil=>exact (ha rfl).elim
  | cons _ _=>rfl

private theorem nonempty (t : PlaneEmbeddingTree.Tree n) (i : Leaf t) : path t i≠[] := by
  intro e
  have h:=(ParityPaths.path_width t i).1
  simp [e] at h

theorem exact_pair (P : Component n) (e : Port n) (h : (nodes P).Nodup) :
    (execute paired (pairWord (environment P) (edge vertex e)) []).val=
      pack (ParityEquation.chord (rooted P)) (chord P e).toList := by
  let x:=pairWord (environment P) (edge vertex e)
  have forward:=PathPoint.exact_point P e h
  change (execute PathPoint.machine x []).val=_ at forward
  have back : (execute other x []).val=pack (path (rooted P)) (point P e.swap).toList := by
    rw [other,thenDo,Compose.exact_result,mk_ok,reverse_ok]
    change (execute PathPoint.machine (pairWord (execute (side true) (pairWord (environment P) (edge vertex e)) []).val _) []).val=_
    rw [halves,ite_eq_left rfl];exact PathPoint.exact_point P e.swap h
  change (execute paired x []).val=_
  cases a:point P e with
  | none=>
    have f : (execute PathPoint.machine x []).val=[]:=by simpa [a,pack] using forward
    rw [paired,selected _ _ _ _ false (test_none _ _ f),ite_eq_right (by decide),fixed_ok]
    simp [chord,a,pack]
  | some i=>
    have f : (execute PathPoint.machine x []).val=record (path (rooted P) i):=by simpa [a,pack] using forward
    rw [paired,selected _ _ _ _ true (test_some _ _ _ f (nonempty _ _)),ite_eq_left rfl]
    cases b:point P e.swap with
    | none=>
      have z : (execute other x []).val=[]:=by simpa [b,pack] using back
      rw [selected _ _ _ _ false (test_none _ _ z),ite_eq_right (by decide),fixed_ok]
      simp [chord,a,b,pack]
    | some j=>
      have z : (execute other x []).val=record (path (rooted P) j):=by simpa [b,pack] using back
      rw [selected _ _ _ _ true (test_some _ _ _ z (nonempty _ _)),ite_eq_left rfl,combined,rec_ok,cat_ok,f,thenDo,Compose.exact_result,z]
      have top : (execute (side true) (record (path (rooted P) j)) []).val=path (rooted P) j:=by
        simpa only [pairWord,List.append_nil,ite_true] using halves true (path (rooted P) j) []
      rw [top]
      simp [chord,a,b,pack,ParityEquation.chord,pairWord]

private theorem pairs (P : Component n) (cs : Edges (Fin n)) :
    (PlaneEmbeddingLookupBits.list P cs).val=cs.filterMap (chord P) := by
  induction cs with
  | nil=>rfl
  | cons e cs ih=>
    have eq : (PlaneEmbeddingLookupBits.pair P e).val=chord P e:=by
      simp only [PlaneEmbeddingLookupBits.pair,chord,(PlaneEmbeddingLookupBits.point_spec ..).1]
    rw [PlaneEmbeddingLookupBits.list,List.filterMap_cons]
    cases q:chord P e <;> simp [eq,ih,q]

def machine := CutMap.machine paired

theorem exact_book (P : Component n) (cs : Edges (Fin n)) (h : (nodes P).Nodup) :
    (execute machine (pairWord (environment P) (tape vertex cs)) []).val=
      ParityMatrix.book (rooted P) (PlaneEmbeddingLookupBits.list P cs).val := by
  rw [pairs]
  exact CutMap.exact_filterMap (fun (_:Unit)=>environment P) (edge vertex)
    (ParityEquation.chord (rooted P)) (fun _=>chord P) paired (fun _ e=>exact_pair P e h) () cs

def reassociate := mk (mk (side true) (thenDo (side false) (side true))) (thenDo (side false) (side false))
def fromPiece := thenDo reassociate machine

theorem from_piece (P : Component n) (cs : Edges (Fin n)) (h : (nodes P).Nodup) :
    (execute fromPiece (pairWord (tally n) (pairWord (VertexContour.piece P) (tape vertex cs))) []).val=
    ParityMatrix.book (rooted P) (PlaneEmbeddingLookupBits.list P cs).val := by
  simp only [fromPiece,reassociate,thenDo,Compose.exact_result,mk_ok,halves,
    Bool.false_eq_true,ite_false,ite_true]
  exact exact_book P cs h

theorem bit_polynomial : ∃ c d : ℕ,∀ w : Word,
    (execute fromPiece w []).val.length+(execute fromPiece w []).cost≤c*(w.length+1)^d := by
  obtain ⟨c,d,h⟩:=WordMachine.cost fromPiece
  exact ⟨c,d,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.PathBook
