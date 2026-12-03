-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BuildModel

namespace MostLikelyDelaunay.BuildBounds
open WordMachine GridForest PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingSpliceBits
open ForestFromEdges (vertex)
open ForestWalkCore (edge pair_size)
open CompileLists (pack pack_append)
open CompilePair (pairWord)
open BuildModel BuildRows VertexContour

theorem piece_size (es T : Edges (Fin n)) (f : Forest T) (v : Fin n) (p : Component n)
    (h : (build (seed es) T)[v]=some p) : (piece p).length≤48*(n+1)^2+1 := by
  have uniq : (nodes p).Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [PlaneEmbeddingSize.vertices_exact _ _ f v p h z]
    split <;> decide
  let s : Finset (Fin n):=⟨nodes p,uniq⟩
  have size : (nodes p).card≤n:=by simpa [s] using Finset.card_le_univ s
  simp only [nodes,Multiset.card_add] at size
  have t : tokens p.1+tokens p.2≤2*(n+1):=by rw [token_count,token_count];omega
  calc
    _≤24*(n+1)*(tokens p.1+tokens p.2)+1:=piece_bound p
    _≤24*(n+1)*(2*(n+1))+1:=by gcongr
    _=_:=by ring

theorem scalar (es T : Edges (Fin n)) (f : Forest T) (v : Fin n) :
    (atWord es T v).length≤48*(n+1)^2+1 := by
  unfold atWord
  cases h:(build (seed es) T)[v] with
  | none=>simp
  | some p=>exact piece_size es T f v p h

private theorem row_size (es T : Edges (Fin n)) (f : Forest T) (v : Fin n) :
    (row (v,key T v,atWord es T v)).length≤60*(n+1)^2 := by
  change (pairWord (vertex v) (pairWord (vertex (key T v)) (atWord es T v))).length≤_
  simp only [pair_size,vertex,CompileUnary.tally,List.length_replicate]
  nlinarith only [scalar es T f v,v.isLt,(key T v).isLt,Nat.zero_le (n^2)]

private theorem pack_bounds (a : α→Word) (xs : List α) (B : ℕ) (h : ∀ x∈xs,(a x).length≤B) :
    (pack a xs).length≤xs.length*(2*B+1) := by
  induction xs with
  | nil=>simp [pack]
  | cons x xs ih=>
    have l:=ih (fun x mem=>h x (.tail _ mem))
    have r:=h x List.mem_cons_self
    change (pairWord (a x) (pack a xs)).length≤(xs.length+1)*(2*B+1)
    rw [pair_size,Nat.add_mul,Nat.one_mul]
    omega

theorem table_size (es T : Edges (Fin n)) (f : Forest T) :
    (pack row (rows es T)).length≤(verticesOf es).length*(120*(n+1)^2+1) := by
  have b:=pack_bounds (@row n) (rows es T) (60*(n+1)^2) (by
    intro x hx
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hx
    exact row_size es T f v)
  simpa only [rows,List.length_map,←Nat.mul_assoc] using b

private theorem bank_le (a : α→Word) (xs : List α) : xs.length≤(pack a xs).length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change xs.length+1≤(pairWord (a x) (pack a xs)).length
    rw [pair_size];omega

def width : FaceCost.P := .times (.k 520) (FaceCost.powP (.plus .var (.k 1)) 3)

theorem room (es T pre tail : Edges (Fin n)) (deg : ∀ v,(atVertex es v).length=3)
    (forest : Forest tail) (eq : T=pre++tail) :
    (pairWord (pack row (rows es tail)) (pack (edge vertex) pre.reverse)).length ≤ width.atN
      ((pairWord (pack row (rows es [])) (pack (edge vertex) T)).length+T.length) := by
  let z:=(pairWord (pack row (rows es [])) (pack (edge vertex) T)).length+T.length
  have len:(verticesOf es).length≤(pack row (rows es [])).length:=by
    simpa only [rows,List.length_map] using bank_le (@row n) (rows es [])
  have p : (pack (edge vertex) pre).length≤(pack (edge vertex) T).length:=by
    rw [eq,pack_append,List.length_append];omega
  have vs:(verticesOf es).length=2*es.length:=by simp [verticesOf,darts,two_mul]
  have dim:=PlaneEmbeddingHandshake.input_size es deg
  have val : z=2*(pack row (rows es [])).length+1+(pack (edge vertex) T).length+T.length:=by
    simp only [z,pair_size]
  have small:n≤z:=by omega
  have N:(verticesOf es).length≤z:=by omega
  have tab:=table_size es tail forest
  have source:(pack row (rows es tail)).length≤z*(120*(z+1)^2+1) :=
    tab.trans (Nat.mul_le_mul N (by gcongr))
  simp only [pair_size,FoldReverse.pack_reverse,width,FaceCost.P.atN,FaceCost.powP_at]
  rw [←val]
  have rest : (pack (edge vertex) pre).length≤z:=by omega
  nlinarith only [source,rest,Nat.zero_le (z^2),Nat.zero_le (z^3),Nat.zero_le z]

end MostLikelyDelaunay.BuildBounds
