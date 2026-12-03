-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ExtractTypes
import MostLikelyDelaunay.CandidateLists
import MostLikelyDelaunay.BoxLists
import MostLikelyDelaunay.MarkAxis
import MostLikelyDelaunay.GraphWitness

namespace MostLikelyDelaunay.CheckerWitness
open LayoutCode LayoutLists CandidateLists BinaryOps ExtractTypes
open BoxLists (allC boolAnd singletonC)
abbrev Names := List N

private theorem map_mem (x : N) (xs : Names) : x.n∈xs.map N.n ↔ x∈xs := by
  refine ⟨fun h=>?_, fun h=>List.mem_map_of_mem h⟩
  obtain ⟨y,hy,e⟩:=List.mem_map.mp h
  exact (show y=x from congrArg N.mk e) ▸ hy

private def fields : Op (List Edge) Names :=
  ((konst (0:ℕ)).pair var).comp ((snd.L.pair (singletonC snd.R)).comp cons).flatE

private theorem endpoints (es : List Edge) :
    (fields.val es).map N.n=GridSparseLabelBits.fields (es.map evalEdge) := by
  change (es.flatMap fun e=>[e.1,e.2]).map N.n=_
  induction es with
  | nil=>rfl
  | cons e es ih=>
    change e.1.n::e.2.n::((es.flatMap fun a=>[a.1,a.2]).map N.n)=
      e.1.n::e.2.n::GridSparseLabelBits.fields (es.map evalEdge)
    rw [ih]

private def namesOK : Op (List Edge×Names) Bool :=
  ((fst.comp fields).pair snd).comp (((snd.pair fst).comp (has injectN)).mapE) |>.comp allC

private def allowed : Op (Names×Edge) Bool :=
  let a:=(snd.L.pair fst).comp (has injectN)
  let b:=(snd.R.pair fst).comp (has injectN)
  choose (boolAnd a b) (konst false) (konst true)

private def edgesOK : Op (List Edge×Names) Bool := (snd.pair fst).comp allowed.mapE |>.comp allC

private theorem names_eq (es : List Edge) (xs : Names) :
    namesOK.val (es,xs)=(xs.map N.n).all (fun n=>GraphWitness.member n (GridSparseLabelBits.fields (es.map evalEdge))) := by
  change (xs.map fun x=>(has injectN).val (x,fields.val es)).all id=_
  simp only [List.all_map,Function.comp_def,id_eq,has_val,GraphWitness.member_spec,←endpoints,map_mem]

private theorem allowed_eq (xs : Names) (e : Edge) :
    allowed.val (xs,e)=GraphWitness.allowed (xs.map N.n) (evalEdge e) := by
  change (if (has injectN).val (e.1,xs) && (has injectN).val (e.2,xs) then false else true)=_
  simp only [has_val,GraphWitness.allowed,evalEdge,GraphWitness.member_spec,map_mem]
  cases decide (e.1∈xs) <;> cases decide (e.2∈xs) <;> rfl

private theorem edges_eq (es : List Edge) (xs : Names) :
    edgesOK.val (es,xs)=(es.map evalEdge).all (GraphWitness.allowed (xs.map N.n)) := by
  change (es.map fun e=>allowed.val (xs,e)).all id=_
  simp only [List.all_map,Function.comp_def,id_eq,allowed_eq]

private theorem distinct (xs : Names) :
    GraphWitness.distinctCount (xs.map N.n)=xs.dedup.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    by_cases h:x∈xs
    · simp [GraphWitness.distinctCount,GraphWitness.member_spec,map_mem,h,ih]
    · simp [GraphWitness.distinctCount,GraphWitness.member_spec,map_mem,h,ih]

def verify : Op ((List Edge × Names) × N) Bool :=
  let count:=fst.R.comp ((dedup injectN).comp (length.comp MarkAxis.binary))
  boolAnd (fst.comp (boolAnd namesOK edgesOK)) ((snd.pair count).comp leOp)

theorem verify_value (es : List Edge) (xs : Names) (k : N) :
    verify.val ((es,xs),k)=(Verify.check (es.map evalEdge) k.n (xs.map N.n)).val := by
  rw [←GraphWitness.check_agrees]
  change ((namesOK.val (es,xs) && edgesOK.val (es,xs)) && decide (k.n≤xs.dedup.length))=_
  rw [names_eq,edges_eq]
  simp only [GraphWitness.check,GraphCompare.execute_threshold,List.headD_cons,distinct]

end MostLikelyDelaunay.CheckerWitness
