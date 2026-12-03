-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.ExtractTypes
import MostLikelyDelaunay.BoxLists
import MostLikelyDelaunay.GraphFaces

namespace MostLikelyDelaunay.ExtractFaces
open ExtractTypes BinaryOps LayoutCode LayoutLists BoxLists
open WordMachine
variable {α β : Type} [Rep α] [Rep β]

def every (xs : Op α (List β)) (p : Op (α×β) Bool) : Op α Bool where
  val a := (xs.val a).all (fun x=>p.val (a,x))
  tm := (CellFresh.allOn xs p).tm
  run a := by
    rw [(CellFresh.allOn xs p).run]
    exact congrArg enc (Bool.eq_iff_iff.mpr ((CellFresh.allOn_iff xs p a).trans List.all_eq_true.symm))

def anyOf (xs : Op α (List β)) (p : Op (α×β) Bool) : Op α Bool :=
  let bs := (var.pair xs).comp p.mapE
  let m := ((konst true).pair bs).comp (CandidateLists.has CandidateLists.boolInject)
  ⟨fun a=>(xs.val a).any (fun x=>p.val (a,x)),m.tm,fun a=>by
    rw [m.run];apply congrArg enc
    change (CandidateLists.has _).val (true,(xs.val a).map (fun x=>p.val (a,x)))=_
    rw [CandidateLists.has_val,Bool.eq_iff_iff,decide_eq_true_eq,List.mem_map,List.any_eq_true]⟩

def faceLabels : Op Face (List N) := consC fst (consC snd.L (singletonC snd.R))
private def six : Op (Face×Face) (List N) := ((fst.comp faceLabels).pair (snd.comp faceLabels)).comp app

theorem encodedLabels (xs : List N) : enc xs=Words.encode (xs.map N.n) := by
  rw [←GraphSearch.bank_bits]
  change CompileLists.pack enc xs=TMRegisterScan.bank ((xs.map N.n).map Nat.bits)
  simp [CompileLists.pack,TMRegisterScan.bank,List.flatMap_map,Function.comp_def,Rep.enc]

def sameFace : Op (Face×Face) Bool where
  val p:=decide (DecoderBits.set (fval p.1)=DecoderBits.set (fval p.2))
  tm:=Compose.machine six.tm (TMTable.compile GraphFaces.routine.control (GraphFaces.coefficient+2))
  run p:=by
    rw [Compose.exact_result,six.run,encodedLabels]
    exact GraphFaces.machine_check (fval p.1) (fval p.2)

private def found : Op (List Face×Face) Bool := anyOf fst ((fst.R.pair snd).comp sameFace)

theorem found_value (fs : List Face) (f : Face) : found.val (fs,f)=
    decide (DecoderBits.set (fval f)∈DecoderBits.faceSet (fs.map fval)) := by
  change fs.any (fun x=>decide (DecoderBits.set (fval f)=DecoderBits.set (fval x)))=_
  rw [Bool.eq_iff_iff,List.any_eq_true,decide_eq_true_eq]
  simp only [DecoderBits.faceSet,List.mem_toFinset,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨x,h,e⟩;exact ⟨fval x,⟨x,h,rfl⟩,e.symm⟩
  · rintro ⟨_,⟨x,h,rfl⟩,e⟩;exact ⟨x,h,e.symm⟩

def triple (diagonal side : Bool) : Op Q Face :=
  match diagonal,side with
  | true,false=>fst.L.pair (fst.R.pair snd.L)
  | true,true=>fst.L.pair (snd.L.pair snd.R)
  | false,false=>fst.L.pair (fst.R.pair snd.R)
  | false,true=>fst.R.pair (snd.L.pair snd.R)

theorem triple_value (q : Q) (d side : Bool) :
    fval ((triple d side).val q)=DecoderBits.triple (qval q) d side := by
  cases d <;> cases side <;> rfl

private def present (s side : Bool) : Op (List Face×Q) Bool :=
  (fst.pair (snd.comp (triple (!s) side))).comp found

private def bit (s side : Bool) (fs : List Face) (q : Q) :=
  decide (ReadDecoder.labelledFace (qval q) (!s) side ∈ DecoderBits.faceSet (fs.map fval))

private theorem present_value (s side : Bool) (fs : List Face) (q : Q) :
    (present s side).val (fs,q)=bit s side fs q := by
  change found.val (fs,(triple (!s) side).val q)=_
  rw [found_value,triple_value,DecoderBits.triple_set];rfl

private def either (a b : Op α Bool) : Op α Bool :=
  ⟨fun i=>a.val i || b.val i,(branch a (konst true) b).tm,fun i=>by
    rw [(branch a (konst true) b).run];change enc (if a.val i then true else b.val i)=_
    cases a.val i <;> rfl⟩

private def decideSign : Op (Bool×Bool) (Option Bool) :=
  branch fst (branch snd (konst none) (konst (some true))) (branch snd (konst (some false)) (konst none))

private def signs : Op (List Face×Q) (Option Bool) :=
  let diagonal (s : Bool):=either (present s false) (present s true)
  ((diagonal true).pair (diagonal false)).comp decideSign

def sign : Op (List Face×Q) (Option Bool) where
  val p:=DecoderCost.read (p.1.map fval) (qval p.2)
  tm:=signs.tm
  run p:=by
    obtain ⟨fs,q⟩:=p
    rw [signs.run];apply congrArg enc
    change decideSign.val ((present true false).val (fs,q) || (present true true).val (fs,q),
      (present false false).val (fs,q) || (present false true).val (fs,q))=_
    simp only [present_value]
    change decideSign.val (bit true false fs q || bit true true fs q,bit false false fs q || bit false true fs q)=
      match bit true false fs q || bit true true fs q,bit false false fs q || bit false true fs q with
      | true,false => some true | false,true => some false | _,_ => none
    cases bit true false fs q || bit true true fs q <;> cases bit false false fs q || bit false true fs q <;> rfl

end MostLikelyDelaunay.ExtractFaces
