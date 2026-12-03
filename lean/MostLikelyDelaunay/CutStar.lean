-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.VertexContour
import MostLikelyDelaunay.BuildCircuit

namespace MostLikelyDelaunay.CutStar
open WordMachine PlaneEmbeddingForest PlaneEmbeddingSplice BuildCircuit
open ForestFromEdges (vertex)
open CompilePair (pairWord)
open ForestWalkCore (edge)
open ForestWalk (tape)
open VertexContour (piece tip node)

def literal (w : Word) : Wire := ⟨fun _=>w,EmptyMachine.fixed w,fun _=>EmptyMachine.fixed_ok ..⟩
def cat (l r : Wire) : Wire := ⟨fun w=>l.val w++r.val w,PrecisionWords.cat l.machine r.machine,
  fun w=>by rw [PrecisionWords.cat_ok,l.correct,r.correct]⟩
def recW (x : Wire) : Wire := ⟨fun w=>TMRegisterScan.record (x.val w),PrecisionWords.recWord x.machine,
  fun w=>by rw [PrecisionWords.rec_ok,x.correct]⟩
def token (b : Bool) (p : Wire) := recW (cat (literal [b]) p)

def make : Wire :=
  let n:=token true input.L
  let a:=token false input.R.L
  let b:=token false input.R.R.L
  let c:=token false input.R.R.R.L
  a.pair (cat n (cat b (cat n (cat c n))))

theorem three (v : Fin n) (a b c : Port n) :
    (execute make.machine (pairWord (vertex v) (tape vertex [a,b,c])) []).val=piece (star v a b c) := by
  rw [make.correct]
  have xs : tape vertex [a,b,c]=pairWord (edge vertex a) (pairWord (edge vertex b) (pairWord (edge vertex c) [])) := rfl
  rw [xs]
  simp only [make,val_pair,val_side,val_input,proj,Bool.false_eq_true,ite_false,ite_true,
    token,recW,cat,literal,List.singleton_append,PlaneEmbeddingSplice.star,piece,VertexContour.node_word,VertexContour.leaf_word,tip,node,List.append_assoc]

def copies (a b c : Wire) := a.pair (b.pair (c.pair (literal [])))
def normalize : Wire :=
  let self:=input.L.pair input.L
  let len:=input.R.apply (GraphScan.machine Fold.sizePass)
  len.test (literal (List.replicate 3 true)) input (input.L.pair (copies self self self))

private def given (v : Fin n) (es : List (Port n)) : Component n :=
  match es with
  | [a,b,c]=>star v a b c
  | _=>star v (v,v) (v,v) (v,v)

private theorem fallback (v : Fin n) (es : List (Port n)) (h : es.length≠3) :
    given v es=star v (v,v) (v,v) (v,v) := by
  match es with
  | []=>rfl
  | [_]=>rfl
  | [_,_]=>rfl
  | [_,_,_]=>exact False.elim (h rfl)
  | _::_::_::_::_=>rfl

private theorem triple (es : List α) (h : es.length=3) : ∃ a b c, es=[a,b,c] := by
  match es with
  | [] | [_] | [_,_] => simp at h
  | [a,b,c] => exact ⟨a,b,c,rfl⟩
  | x::y::z::w::us => simp [List.length_cons] at h

def machine := Compose.machine normalize.machine make.machine

theorem exact (v : Fin n) (es : List (Port n)) :
    (execute machine (pairWord (vertex v) (tape vertex es)) []).val=piece (given v es) := by
  have norm : (execute normalize.machine (pairWord (vertex v) (tape vertex es)) []).val=
      if es.length=3 then pairWord (vertex v) (tape vertex es) else
        pairWord (vertex v) (tape vertex [(v,v),(v,v),(v,v)]) := by
    rw [normalize.correct]
    have count := Fold.count (edge vertex) es
    change (execute _ (tape vertex es) []).val=List.replicate es.length true at count
    simp only [normalize,val_test,val_apply,val_side,val_input,proj,ite_true,Bool.false_eq_true,ite_false,
      literal,val_pair,copies,count]
    by_cases yes:es.length=3
    · simp [yes]
    · have ne : List.replicate es.length true≠List.replicate 3 true := by
        intro eq
        exact yes (by simpa using congrArg List.length eq)
      simp only [ne,yes,ite_false]
      rfl
  rw [machine,Compose.exact_result,norm]
  by_cases h:es.length=3
  · rw [ite_eq_left h]
    obtain ⟨a,b,c,eq⟩:=triple es h
    rw [eq]
    exact three v a b c
  · rw [ite_eq_right h,fallback v es h,three]

end MostLikelyDelaunay.CutStar
