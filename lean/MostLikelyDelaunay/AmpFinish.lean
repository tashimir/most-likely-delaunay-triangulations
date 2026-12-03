-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.AmpFront
import MostLikelyDelaunay.SiteRead
import MostLikelyDelaunay.SiteWidth
import MostLikelyDelaunay.LastSites
import MostLikelyDelaunay.RepeatedConstruction

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
namespace MostLikelyDelaunay.AmpFinish
open LayoutCode SiteFractions SiteFields SingleSchedule GeomTemplate GeomTable
open scoped ParamArithmetic

abbrev Header := (ℕ×ℕ) × (ℕ×ℕ)
abbrev Input := Header × (List XY × List XY × List RawMark)

def numbers : Op (Header × (List XY × List XY)) ScheduleParams.Input :=
  let c:=(fst.L.R.pair fst.R.R).comp AmpFront.code
  fst.L.L.pair ((snd.L.comp length).pair ((snd.R.comp length).pair ((snd.R.comp SiteWidth.listWidth).pair (c.pair fst.R.L))))

def precision (F : Constants) : Op ScheduleParams.Input (Frac×Frac) :=
  let sigma : Op ScheduleParams.Input Frac :=
    ⟨fun i=>SiteRead.fraction ((ScheduleParams.sig F).val i),SiteRead.scale F,SiteRead.scheduled_scale F⟩
  let tau : Op ScheduleParams.Input Frac :=
    ⟨fun i=>SiteRead.fraction ((ScheduleParams.tau F).val i),SiteRead.tolerance F,SiteRead.scheduled_tolerance F⟩
  sigma.pair tau

def fromData (F : Constants) : Op Input (List XY) :=
  let i:=(fst.pair (snd.L.pair snd.R.L)).comp numbers
  ((i.comp (precision F)).pair (snd.R.R.pair snd.R.L)).comp LastSites.move

theorem centres {raw : List GridEdgeListProducer.Arc} (A : Template raw) (code : ℕ) :
    (S raw code).length=GeomSize.count A code := by
  let r:=Separate.radius (p raw code) (c raw code)
  let k:=(VisibilityOutline.centres A.D).length
  have one (i : Block code) : (c raw code i).length=k := by
    have e:=(A.allScales (params i).1 (params i).2).2.1
    change (SingleConstruction.baseCentres raw (t i) (u i)).length=k
    rw [e,List.length_map]
  have many (xs : List (Block code)) :
      (xs.flatMap (fun i=>(c raw code i).map (Separate.shift r i))).length=xs.length*k := by
    induction xs with
    | nil=>simp
    | cons i xs ih=>rw [List.flatMap_cons,List.length_append,List.length_map,one,ih,List.length_cons,Nat.succ_mul];omega
  rw [GeomSize.exact_count]
  change ((List.finRange (table code).length).flatMap _).length=_
  rw [many (List.finRange _),List.length_finRange]

theorem measured {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap reps H : ℕ)
    (cs xs : List XY) (hc : cs.map xy=S raw (key cap reps)) (hx:xs.map xy=sites raw (key cap reps))
    (ok : ∀ p∈xs,good p) :
    let code:=key cap reps
    numbers.val (((Suitable.budget raw,cap),H,reps),cs,xs)=
      (Suitable.budget raw,GeomSize.count A code,(sites raw code).length,FaceCost.width (sites raw code),code,H) := by
  have cn:=congrArg List.length hc
  have xn:=congrArg List.length hx
  rw [List.length_map,centres A] at cn
  rw [List.length_map] at xn
  change (_,cs.length,xs.length,SiteWidth.listWidth.val xs,AmpFront.code.val (cap,reps),H)=_
  rw [cn,xn,SiteWidth.measured xs ok,hx,AmpFront.encodes]
  rfl

attribute [local irreducible] CellJitter.sites LastSites.move GeomTable.sites GeomTable.table
  Marked.marks ProbSemantic.geometric

theorem canonical {raw : List GridEdgeListProducer.Arc} (A : Template raw) (F : Constants)
    (cap reps H : ℕ) (cs xs : List XY) (ms : List RawMark) (cEq : cs.map xy=S raw (key cap reps))
    (xEq : xs.map xy=sites raw (key cap reps)) (mEq : ms.map mark=Marked.marks A (key cap reps))
    (hm : ∀ t∈ms,validMark t) (hx : ∀ x∈xs,good x) (hg : 0<F.tailPower)
    (hn : 0<(sites raw (key cap reps)).length) (hb : 0<beta F raw)
    (ht : 0<ProbSchedule.tolerance F A (key cap reps) (RepeatedSchedule.target H)) :
    let ys:=(fromData F).val (((Suitable.budget raw,cap),H,reps),cs,xs,ms)
    (∀ y∈ys,good y) ∧ ys.map xy=List.ofFn (ProbSemantic.geometric F A (key cap reps) (RepeatedSchedule.target H)).centres := by
  let code:=key cap reps
  let i:=numbers.val (((Suitable.budget raw,cap),H,reps),cs,xs)
  let τ:=ProbSchedule.tolerance F A code (RepeatedSchedule.target H)
  let s:=ProbSchedule.index F raw code
  let σ:=RepeatedGuard.sigma raw code s τ
  have prec : (ScheduleParams.process F).val i=(σ,τ) := by
    rw [show i=_ from measured A cap reps H cs xs cEq xEq hx]
    exact ScheduleParams.correct F _ _ _ _ code H hg hn hb
  have ds:=(SiteRead.reads ((ScheduleParams.sig F).val i))
  have dt:=(SiteRead.reads ((ScheduleParams.tau F).val i))
  let p:=(precision F).val i
  have sv : val p.1=σ:=ds.2.trans (congrArg Prod.fst prec)
  have tv : val p.2=τ:=dt.2.trans (congrArg Prod.snd prec)
  have sp:0<val p.1:=sv.symm ▸ RepeatedGuard.positive raw code s τ
  have tp:0<val p.2:=tv.symm ▸ ht
  obtain ⟨a,b⟩:=LastSites.acts p.1 p.2 ms xs ds.1 dt.1 sp tp hm hx
  refine ⟨a,b.trans ?_⟩
  rw [xEq,mEq,sv,tv]
  unfold ProbSemantic.geometric
  exact RepeatedGuard.coordinates A code s τ

open MeasureTheory in
theorem positivity {raw : List GridEdgeListProducer.Arc} (A : Template raw) (F : Constants)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Valid F ν μ) (degree : SingleConstruction.Degree raw) (simple : SingleConstruction.Simple raw)
    (v : Fin (GridSparseLabels.names raw).length) (H reps : ℕ) (hr : 0<reps) :
    let code:=key (bound F raw) reps
    0<(sites raw code).length ∧ 0<beta F raw ∧ 0<ProbSchedule.tolerance F A code (RepeatedSchedule.target H) := by
  let code:=key (bound F raw) reps
  obtain ⟨hb,_,b,_⟩:=V.block raw A degree simple v
  let q : Probability.Cells A.D:=.inl ⟨v,Probability.marked A.D A.contacts v⟩
  let row:=copyIdx (bound F raw) reps ⟨0,hr⟩ b
  have x:Fin (sites raw code).length:=(chart A row q).vertex 0
  have c:0<GeomSize.count A code:=Fintype.card_pos_iff.mpr ⟨⟨row,q⟩⟩
  have d:=V.density_pos
  refine ⟨Nat.zero_lt_of_lt x.isLt,hb,?_⟩
  exact div_pos (ScheduleParams.target_positive H) (by positivity)

end MostLikelyDelaunay.AmpFinish
