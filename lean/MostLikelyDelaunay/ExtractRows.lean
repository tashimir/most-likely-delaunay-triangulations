-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ExtractFaces

namespace MostLikelyDelaunay.ExtractRows
open LayoutCode LayoutLists BinaryOps BoxLists
open ExtractTypes ExtractFaces

private theorem optionInj : Function.Injective (@enc (Option Bool) _) := by
  intro x y h
  have eq : x.toList=y.toList:=LayoutFaces.bank_inj _ CandidateLists.boolInject h
  cases x <;> cases y <;> simp_all

private def eqOpt {α : Type} [Rep α] (a b : Op α (Option Bool)) : Op α Bool where
  val x := a.val x==b.val x
  tm := (Op.test optionInj a b (konst true) (konst false)).tm
  run x:=by
    rw [(Op.test optionInj a b (konst true) (konst false)).run]
    change enc (if a.val x=b.val x then true else false)=_
    apply congrArg enc
    rw [Bool.eq_iff_iff,beq_iff_eq]
    by_cases h:a.val x=b.val x <;> simp [h]

def readable : Op (Option Bool) Bool :=
  optionC var (konst false) (konst true)
theorem readable_val (s : Option Bool) : readable.val s=s.isSome := by cases s <;> rfl

private def marked : Op (List Face×Row) (Option Bool) := (fst.pair snd.R.L).comp sign
private def agreeing : Op ((List Face×Option Bool)×Q) Bool := eqOpt ((fst.L.pair snd).comp sign) fst.R
private def alignedRow : Op (List Face×Row) Bool :=
  let same := ((fst.pair marked).pair snd.R.R).comp (every snd ((fst.L.pair snd).comp agreeing))
  boolAnd (marked.comp readable) same

private def keep : Op (List Face×Row) (List N) :=
  branch (eqOpt marked (konst (some true))) (singletonC snd.L) (konst [])

private def signs (fs : List Face) := DecoderCost.read (fs.map fval)

private theorem row_check (fs : List Face) (r : Row) : alignedRow.val (fs,r)=
    ((signs fs (qval r.2.1)).isSome && (r.2.2.all fun q=>signs fs (qval q)==signs fs (qval r.2.1))) := by
  change (readable.val (signs fs (qval r.2.1)) && _) = _
  rw [readable_val]
  rfl

def aligned : Op (List Face×List Row) Bool := every snd ((fst.L.pair snd).comp alignedRow)

theorem aligned_val (fs : List Face) (rs : List Row) : aligned.val (fs,rs)=
    DecoderProgram.aligned (DecoderCost.read (fs.map fval)) (rs.map rval) := by
  change rs.all (fun r=>alignedRow.val (fs,r))=_
  simp only [row_check,DecoderProgram.aligned,List.all_map,rval,Function.comp_def,signs]

def chosen : Op (List Face×List Row) (List N) := keep.flatE

theorem chosen_val (fs : List Face) (rs : List Row) : (chosen.val (fs,rs)).map N.n=
    DecoderProgram.selected (DecoderCost.read (fs.map fval)) (rs.map rval) := by
  change (rs.flatMap (fun r=> if signs fs (qval r.2.1)==some true then [r.1] else [])).map N.n=_
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    rw [List.flatMap_cons,List.map_append,ih]
    simp only [DecoderProgram.selected,List.map_cons,List.filter_cons]
    change (if signs fs (qval r.2.1)==some true then [r.1] else []).map N.n ++ _=
      List.map DecoderProgram.Row.name
        (if signs fs (qval r.2.1)==some true then rval r::_ else _)
    cases signs fs (qval r.2.1)==some true <;> rfl

end MostLikelyDelaunay.ExtractRows
