-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ContourRoute
import MostLikelyDelaunay.Rotate

namespace MostLikelyDelaunay.ContourJoin
open WordMachine PlaneEmbeddingForest PlaneEmbeddingSplice VertexContour
open Fold PrecisionWords CompilePair CompileLists
open ForestFromEdges (vertex)
open ForestWalkCore (edge)
open EmptyMachine (fixed fixed_ok)

def circle := cat (side true) (side false)
theorem circle_ok (P : Component n) :
    (execute circle (piece P) []).val=pack id (tour P.1++tour P.2) := by
  simp only [circle,cat_ok,piece,halves,ite_true,Bool.false_eq_true,ite_false,pack_append,branch]

def cutM := thenDo (mk (cat (fixed [false]) (side true)) (thenDo (side false) circle)) Rotate.machine

theorem exact_cut (e : Port n) (P : Component n) (b : Branch (Fin n) (Port n))
    (h : PlaneEmbeddingSplice.cut e P=some b) :
    (execute cutM (pairWord (edge vertex e) (piece P)) []).val=branch b := by
  obtain ⟨pre,post,split,missing,out⟩:=ContourRoute.cut_at_port _ _ _ h
  simp only [cutM,thenDo,Compose.exact_result,mk_ok,cat_ok,fixed_ok,halves,ite_true,
    Bool.false_eq_true,ite_false,circle_ok]
  change (execute Rotate.machine (pairWord (tip e) (pack id (tour P.1++tour P.2))) []).val=branch b
  rw [split,Rotate.first_cut _ _ _ missing,branch,out]

def swap := mk (side false) (side true)
theorem swap_ok (e : Port n) : (execute swap (edge vertex e) []).val=edge vertex e.swap := by
  change (execute swap (pairWord (vertex e.1) (vertex e.2)) []).val=_
  simp only [swap,mk_ok,halves,ite_true,Bool.false_eq_true,ite_false]
  rfl

private def half (l : Bool) := thenDo (mk (if l then side true else thenDo (side true) swap)
    (thenDo (side false) (side l))) cutM
def machine := mk (half true) (half false)

theorem exact_join (e : Port n) (P Q S : Component n) (h : PlaneEmbeddingSplice.join e e.swap P Q=some S) :
    (execute machine (pairWord (edge vertex e) (pairWord (piece P) (piece Q))) []).val=piece S := by
  cases a:PlaneEmbeddingSplice.cut e P with
  | none=>simp [PlaneEmbeddingSplice.join,a] at h
  | some l=>
    cases b:PlaneEmbeddingSplice.cut e.swap Q with
    | none=>simp [PlaneEmbeddingSplice.join,a,b] at h
    | some r=>
      have eq:(l,r)=S:=by simpa [PlaneEmbeddingSplice.join,a,b] using h
      subst S
      simp only [machine,mk_ok,half,thenDo,Compose.exact_result,halves,ite_true,Bool.false_eq_true,
        ite_false,swap_ok]
      rw [exact_cut _ _ _ a,exact_cut _ _ _ b]
      rfl

end MostLikelyDelaunay.ContourJoin
