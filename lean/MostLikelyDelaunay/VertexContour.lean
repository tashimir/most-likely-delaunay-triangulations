-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ForestFromEdges
import MostLikelyDelaunay.PlaneEmbeddingLookupBits
import MostLikelyDelaunay.PrecisionWords

namespace MostLikelyDelaunay.VertexContour
open WordMachine PlaneEmbeddingSplice PlaneEmbeddingForest
open ForestFromEdges (vertex vertex_injective)
open CompilePair (pairWord)
open ForestWalkCore (edge)
open CompileLists (pack pack_append)
open TMRegisterScan (record)

def tip (e : Port n) : Word := false::edge vertex e
def node (v : Fin n) : Word := true::vertex v

def tour : Branch (Fin n) (Port n) → List Word
  | .tip d=>[tip d]
  | .node v l r=>[node v]++tour l++[node v]++tour r++[node v]

def branch (b : Branch (Fin n) (Port n)) := pack id (tour b)
def piece (P : Component n) := pairWord (branch P.1) (branch P.2)

theorem token_injective (n : ℕ) : Function.Injective (@tip n) := by
  intro a b e
  have eq : pairWord (vertex a.1) (vertex a.2)=pairWord (vertex b.1) (vertex b.2) := List.cons.inj e |>.2
  have get (s : Bool) := congrArg (fun w=>(execute (Fold.side s) w []).val) eq
  exact Prod.ext (vertex_injective n (by simpa only [Fold.halves,ite_true] using get true))
    (vertex_injective n (by simpa only [Fold.halves,Bool.false_eq_true,ite_false] using get false))

theorem leaf_word (d : Port n) : branch (.tip d)=record (tip d) := by simp [branch,tour,pack]
theorem node_word (v : Fin n) (l r : Branch (Fin n) (Port n)) :
    branch (.node v l r)=record (node v)++branch l++record (node v)++branch r++record (node v) := by
  simp [branch,tour,pack,List.append_assoc]

private theorem tip_size (e : Port n) : (record (tip e)).length≤8*(n+1) := by
  change (record (false::pairWord (vertex e.1) (vertex e.2))).length≤_
  simp only [Bootstrap.record_size,List.length_cons,pairWord,List.length_append,
    vertex,CompileUnary.tally,List.length_replicate]
  have:=e.1.isLt;have:=e.2.isLt;omega

theorem branch_bound (b : Branch (Fin n) (Port n)) :
    (branch b).length≤12*(n+1)*PlaneEmbeddingSpliceBits.tokens b := by
  induction b with
  | tip e=>rw [leaf_word];have:=tip_size e;change _≤12*(n+1)*1;omega
  | node v l r hl hr=>
    rw [node_word]
    simp only [List.length_append,node,Bootstrap.record_size,List.length_cons,vertex,
      CompileUnary.tally,List.length_replicate,PlaneEmbeddingSpliceBits.tokens]
    nlinarith only [hl,hr,v.isLt]

theorem piece_bound (P : Component n) :
    (piece P).length≤24*(n+1)*(PlaneEmbeddingSpliceBits.tokens P.1+PlaneEmbeddingSpliceBits.tokens P.2)+1 := by
  simp only [piece,pairWord,List.length_append,Bootstrap.record_size]
  nlinarith only [branch_bound P.1,branch_bound P.2,Nat.zero_le (branch P.2).length]

end MostLikelyDelaunay.VertexContour
