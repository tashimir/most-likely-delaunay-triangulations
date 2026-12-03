-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ExtractRows

namespace MostLikelyDelaunay.ExtractBlocks
open LayoutCode LayoutLists BinaryOps BoxLists
open ExtractTypes ExtractFaces
abbrev Env := List Face × List Edge

private def containsN : Op (N×List N) Bool := CandidateLists.has injectN

theorem containsN_value (a : N) (xs : List N) : containsN.val (a,xs)=decide (a.n∈xs.map N.n) := by
  rw [containsN,CandidateLists.has_val]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · exact fun h=>List.mem_map_of_mem h
  · intro h;obtain ⟨b,hb,e⟩:=List.mem_map.mp h
    have eq:b=a:=by cases b; cases a; simpa using e
    exact eq ▸ hb

private def safeEdge : Op (List N×Edge) Bool :=
  let u:=(snd.L.pair fst).comp containsN
  let v:=(snd.R.pair fst).comp containsN
  branch (boolAnd u v) (konst false) (konst true)
private def safe : Op (List N×List Edge) Bool := every snd ((fst.L.pair snd).comp safeEdge)

private theorem safe_value (vs : List N) (es : List Edge) : safe.val (vs,es)=
    DecoderCost.safe (es.map evalEdge) (vs.map N.n) := by
  change es.all (fun e=>if containsN.val (e.1,vs) && containsN.val (e.2,vs) then false else true)=_
  simp only [containsN_value,DecoderCost.safe,List.all_map,Function.comp_def,evalEdge]
  apply congrArg (fun f : Edge→Bool=>es.all f)
  funext e
  have negated (b : Bool) : (if b then false else true)=!b := by cases b <;> rfl
  exact negated _

private def bridges : Op (List Face×List Q) Bool :=
  every snd (((fst.L.pair snd).comp sign).comp ExtractRows.readable)

private theorem bridges_value (fs : List Face) (qs : List Q) : bridges.val (fs,qs)=
    (qs.map qval).all (fun q=>(DecoderCost.read (fs.map fval) q).isSome) := by
  change qs.all (fun q=>ExtractRows.readable.val (DecoderCost.read (fs.map fval) (qval q)))=_
  simp only [ExtractRows.readable_val,List.all_map,Function.comp_def]

private def outNames : Op (Env×Block) (List N) := (fst.L.pair snd.L).comp ExtractRows.chosen

def block : Op (Env×Block) (List (List N)) :=
  let base:=(fst.L.pair snd.L).comp ExtractRows.aligned
  let contact:=(fst.L.pair snd.R).comp bridges
  let independent:=(outNames.pair fst.R).comp safe
  branch (boolAnd (boolAnd base contact) independent) (singletonC outNames) (konst [])

theorem block_value (fs : List Face) (es : List Edge) (b : Block) :
    (block.val ((fs,es),b)).map (List.map N.n)=
    (DecoderCost.eligible (fs.map fval) (es.map evalEdge) (bval b)).toList := by
  let vs:=ExtractRows.chosen.val (fs,b.1)
  have hn:vs.map N.n=DecoderProgram.selected (DecoderCost.read (fs.map fval)) (b.1.map rval):=
    ExtractRows.chosen_val fs b.1
  change (if (ExtractRows.aligned.val (fs,b.1) && bridges.val (fs,b.2)) && safe.val (vs,es)
    then [vs] else []).map _=_
  rw [ExtractRows.aligned_val,bridges_value,safe_value,hn]
  unfold DecoderCost.eligible
  let ok:=(DecoderProgram.aligned (DecoderCost.read (fs.map fval)) (b.1.map rval) &&
    (b.2.map qval).all (fun q=>(DecoderCost.read (fs.map fval) q).isSome)) &&
    DecoderCost.safe (es.map evalEdge) (DecoderProgram.selected (DecoderCost.read (fs.map fval)) (b.1.map rval))
  change (if ok then [vs] else []).map _=(if ok then some _ else none).toList
  cases ok with
  | false=>rfl
  | true=>exact congrArg (fun t=>[t]) hn

def candidates : Op (Env×List Block) (List (List N)) := block.flatE

theorem candidates_val (fs : List Face) (es : List Edge) (bs : List Block) :
    (candidates.val ((fs,es),bs)).map (List.map N.n)=
    (bs.map bval).filterMap (DecoderCost.eligible (fs.map fval) (es.map evalEdge)) := by
  change (bs.flatMap fun b=>block.val ((fs,es),b)).map (List.map N.n)=_
  induction bs with
  | nil=>rfl
  | cons b bs ih=>
    rw [List.flatMap_cons,List.map_append,block_value,ih,List.map_cons,List.filterMap_cons]
    cases DecoderCost.eligible (fs.map fval) (es.map evalEdge) (bval b) <;> rfl

end MostLikelyDelaunay.ExtractBlocks
