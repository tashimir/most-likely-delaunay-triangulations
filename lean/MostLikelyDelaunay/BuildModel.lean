-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BuildRows
import MostLikelyDelaunay.VertexContour
import MostLikelyDelaunay.PlaneEmbeddingHandshake

namespace MostLikelyDelaunay.BuildModel
open WordMachine BuildRows GridForest PlaneEmbeddingSplice PlaneEmbeddingForest
open VertexContour (piece)

def verticesOf (es : Edges (Fin n)) := (darts es).map Prod.fst
def atWord (whole T : Edges (Fin n)) (v : Fin n) : Word :=
  (((build (seed whole) T)[v]).map piece).getD []

def rows (whole T : Edges (Fin n)) : List (Entry n) :=
  (verticesOf whole).map (fun v=>(v,key T v,atWord whole T v))

theorem covered (whole : Edges (Fin n)) (degree : ∀ v,(atVertex whole v).length=3) (v : Fin n) :
    v∈verticesOf whole := by
  have live : (atVertex whole v)≠[]:=by intro eq;have h:=degree v;rw [eq] at h;cases h
  obtain ⟨e,he⟩:=List.exists_mem_of_ne_nil _ live
  obtain ⟨d,h⟩:=List.mem_filter.mp he
  exact List.mem_map.mpr ⟨e,d,by simpa using h⟩

private theorem look {α β : Type} [DecidableEq α] (f : α→β) (vs : List α) (v : α) (h : v∈vs) :
    (vs.map (fun x=>(x,f x))).lookup v=some (f v) := by
  induction vs with
  | nil=>simp at h
  | cons a vs ih=>
    by_cases eq:a=v
    · subst v;simp
    · have ht : v∈vs := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      have no : (v==a)=false:=by simpa using Ne.symm eq
      simp [List.lookup_cons,no,ih ht]

theorem lookup (whole T : Edges (Fin n)) (degree : ∀ v,(atVertex whole v).length=3) (v : Fin n) :
    (rows whole T).lookup v=some (key T v,atWord whole T v) :=
  look (fun x=>(key T x,atWord whole T x)) _ _ (covered whole degree v)

theorem seed_rows (whole : Edges (Fin n)) :
    rows whole []=(darts whole).map (fun e=>(e.1,e.1,piece (seed whole e.1))) := by
  simp [rows,verticesOf,List.map_map,atWord,build,key,splitEdges,representative,Function.comp_def]

theorem key_cons (T : Edges (Fin n)) (e : Port n) (apart : ¬Reach T e.1 e.2) (v : Fin n) :
    key (e::T) v=rename (key T e.1) (key T e.2) (key T v) := by
  have h : key T e.1≠key T e.2:=fun eq=>apart (((correct T).2.2 ..).mp eq)
  unfold key at *
  simp only [splitEdges,h,ite_false,representative]

theorem merge_exists (whole T : Edges (Fin n)) (e : Port n) (degree : ∀ v,(atVertex whole v).length=3)
    (sub : ∀ x∈e::T,x∈whole) (acyclic : Forest (e::T)) :
    ∃ L R S : Component n,(build (seed whole) T)[e.1]=some L ∧
      (build (seed whole) T)[e.2]=some R ∧ join e e.swap L R=some S := by
  cases acyclic with
  | join _ _ forest apart=>
    have subT : ∀ x∈T,x∈whole:=fun x h=>sub x (.tail _ h)
    obtain ⟨L,l,_⟩:=assemble whole T degree subT forest e.1
    obtain ⟨R,r,_⟩:=assemble whole T degree subT forest e.2
    obtain ⟨S,h,_⟩:=assemble whole (e::T) degree sub (.join e T forest apart) e.1
    refine ⟨L,R,S,l,r,?_⟩
    simpa [build,l,r] using h

theorem refresh_eq (whole T : Edges (Fin n)) (e : Port n) (apart : ¬Reach T e.1 e.2)
    {L R S : Component n} (l : (build (seed whole) T)[e.1]=some L)
    (r : (build (seed whole) T)[e.2]=some R) (j : join e e.swap L R=some S) :
    (rows whole T).map (refresh (key T e.1,key T e.2,piece S))=rows whole (e::T) := by
  simp only [rows,List.map_map]
  apply List.map_congr_left
  intro v _
  rw [Function.comp_apply]
  by_cases use : key T v=key T e.1 ∨ key T v=key T e.2
  · have changed : (build (seed whole) (e::T))[v]=some S:=by simp [build,use,l,r,j]
    simp only [refresh,use,ite_true,atWord,changed,Option.map_some,Option.getD_some,key_cons T e apart]
    rcases use with h|h <;> simp [rename,h]
  · have same : (build (seed whole) (e::T))[v]=(build (seed whole) T)[v]:=by simp [build,use]
    have ne : key T v≠key T e.1 :=fun eq=>use (Or.inl eq)
    have other : key T v≠key T e.2:=fun eq=>use (Or.inr eq)
    simp [refresh,atWord,same,key_cons T e apart,rename,ne,other]

end MostLikelyDelaunay.BuildModel
