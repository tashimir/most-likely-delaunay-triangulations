-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PathScan
import MostLikelyDelaunay.VertexContour
import MostLikelyDelaunay.PlaneEmbeddingSize

namespace MostLikelyDelaunay.PathRoute
open WordMachine PathScan VertexContour PlaneEmbeddingSplice PlaneEmbeddingForest
open PlaneEmbeddingInput PlaneEmbeddingTree
open ForestFromEdges (vertex vertex_injective)
open CompileUnary (tally)

def heading (dir : Bool) (v : Fin n) := dir::vertex v

def route : (b : Branch (Fin n) (Port n)) → Leaf (shape b) → List Word
  | .tip _,_=>[]
  | .node v l _,.inl i=>heading false v::route l i
  | .node v _ r,.inr i=>heading true v::route r i

def rootRoute (P : Component n) : Leaf (rooted P) → List Word
  | .inl i=>(false::tally n)::route P.1 i
  | .inr i=>(true::tally n)::route P.2 i

theorem frozen (xs : List Word) (k : Word) (s : List Word) :
    xs.foldl advance (k,true,s)=(k,true,s) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simpa only [List.foldl_cons,advance,ite_true] using ih

def Fits (s : List Word) (b : Branch (Fin n) (Port n)) :=
  ∀ v∈vertices b,∀ d : Bool,s.headD []≠heading d v

private theorem push (k v : Word) (s : List Word)
    (ok : ∀ d : Bool,s.headD []≠d::v) :
    advance (k,false,s) (true::v)=(k,false,(false::v)::s) := by
  change (k,false,update v s)=_
  rw [update,ite_eq_right (ok false),ite_eq_right (ok true)]

private theorem turn (k v : Word) (s : List Word) :
    advance (k,false,(false::v)::s) (true::v)=(k,false,(true::v)::s) := by simp [advance,update]

private theorem close (k v : Word) (s : List Word) :
    advance (k,false,(true::v)::s) (true::v)=(k,false,s) := by simp [advance,update]

def result (k : Word) (s : List Word) (x : Option (List Word)) : Frame :=
  match x with
  | none=>(k,false,s)
  | some r=>(k,true,r.reverse++s)

theorem branch_fold (d : Port n) (b : Branch (Fin n) (Port n)) (s : List Word)
    (unique : (vertices b).Nodup) (apart : Fits s b) :
    (tour b).foldl advance (tip d,false,s)=result (tip d) s ((locate d b).map (route b)) := by
  induction b generalizing s with
  | tip a=>
    by_cases eq:d=a
    · subst a;simp [tour,advance,tip,locate,route,result,Option.map]
    · have diff : tip d≠tip a:=fun h=>eq (token_injective _ h)
      simp only [tour,List.foldl_cons,List.foldl_nil,advance,Bool.false_eq_true,ite_false]
      change (tip d,decide (tip d=tip a),s)=_
      simp [diff,locate,eq,result]
  | node v l r ihl ihr=>
    have h : ({v}+(vertices l+vertices r)).Nodup:=by simpa only [vertices,add_assoc] using unique
    obtain ⟨_,hu,ho⟩:=Multiset.nodup_add.mp h
    obtain ⟨hl,hr,_⟩:=Multiset.nodup_add.mp hu
    have fresh (q : Bool) : s.headD []≠q::vertex v:=apart v (by simp [vertices]) q
    have below (t : Branch (Fin n) (Port n)) (bt : Bool) (mem : ∀ u∈vertices t,u∈vertices l+vertices r) :
        Fits ((bt::vertex v)::s) t := by
      intro u e c same
      have eqv: v=u:=vertex_injective n (List.cons.inj same).2
      exact Multiset.disjoint_left.mp ho (by simp) (eqv ▸ mem u e)
    have L:=ihl ((false::vertex v)::s) hl (below l false (fun _ e=>Multiset.mem_add.mpr (.inl e)))
    have R:=ihr ((true::vertex v)::s) hr (below r true (fun _ e=>Multiset.mem_add.mpr (.inr e)))
    simp only [tour,List.foldl_append,List.foldl_cons,List.foldl_nil,node,push _ _ _ fresh,L]
    cases a:locate d l with
    | some i=>
      simp [a,result,locate,route,heading,advance,frozen,List.append_assoc,Option.map]
    | none=>
      simp only [Option.map_none,result,turn,R]
      cases b:locate d r with
      | some j=>simp [a,b,locate,route,heading,advance,List.append_assoc,Option.map]
      | none=>simp [a,b,locate,close,Option.map]

def rootTour (P : Component n) :=
  [true::tally n]++tour P.1++[true::tally n]++tour P.2++[true::tally n]

theorem root_fold (P : Component n) (d : Port n) (nodup : (nodes P).Nodup) :
    (rootTour P).foldl advance (tip d,false,[])=result (tip d) [] ((point P d).map (rootRoute P)) := by
  obtain ⟨hl,hr,_⟩:=Multiset.nodup_add.mp nodup
  have below (t : Branch (Fin n) (Port n)) (c : Bool) : Fits [c::tally n] t := by
    intro v _ k same
    have l:=congrArg List.length (List.cons.inj same).2
    simp only [vertex,tally,List.length_replicate] at l
    omega
  have left:=branch_fold d P.1 [false::tally n] hl (below _ _)
  have right:=branch_fold d P.2 [true::tally n] hr (below _ _)
  have first : advance (tip d,false,[]) (true::tally n)=(tip d,false,[false::tally n]) :=
    push _ _ _ (by intro d;simp)
  simp only [rootTour,List.foldl_append,List.foldl_cons,List.foldl_nil,first,left]
  cases a:locate d P.1 with
  | some i=>simp [point,a,result,rootRoute,advance,frozen,Option.map]
  | none=>
    simp only [Option.map_none,result,turn,right]
    cases b:locate d P.2 with
    | some j=>simp [point,a,b,rootRoute,advance,Option.map]
    | none=>simp [point,a,b,close,Option.map]

end MostLikelyDelaunay.PathRoute
