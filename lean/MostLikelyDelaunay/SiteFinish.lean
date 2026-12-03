-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.LastSites
import MostLikelyDelaunay.GridSiteHeader

set_option maxHeartbeats 2400000
namespace MostLikelyDelaunay.SiteFinish
open scoped ParamArithmetic
open LayoutCode SiteFractions SiteFields Enumerated CandidateTemplate SingleSchedule

abbrev Input := (ℕ×ℕ) × (List XY × List XY × List RawMark)
def fromData (F : Constants) : Op Input (List XY) :=
  let p:=(fst.pair (snd.L.pair snd.R.L)).comp (GridSiteHeader.parameters F)
  (p.pair (snd.R.R.pair snd.R.L)).comp LastSites.move

set_option maxRecDepth 4096 in
theorem canonical {raw : List GridEdgeListProducer.Arc} (A : Template raw) (F : Constants)
    (cs xs : List XY) (ms : List RawMark) (cEq : cs.map xy=S raw (bound F raw))
    (xEq : xs.map xy=sites raw (bound F raw)) (mEq : ms.map mark=GeometryMarked.marks A (bound F raw))
    (hm : ∀ m∈ms,validMark m) (hx : ∀ x∈xs,good x) (hg : 0<F.tailPower)
    (hn : 0<(sites raw (bound F raw)).length) (hb : 0<beta F raw) (ht : 0<tolerance F A) :
    let ys:=(fromData F).val ((Suitable.budget raw,bound F raw),cs,xs,ms)
    (∀ y∈ys,good y) ∧ ys.map xy=List.ofFn (SingleGuard.geometric A F).centres := by
  let b:=bound F raw
  let i:=GridSiteHeader.numbers.val ((Suitable.budget raw,b),cs,xs)
  have input : i=ParamFinal.dataWith F A (FaceCost.width (sites raw b)) :=
    GridSiteHeader.measured F A cs xs cEq xEq hx
  have q:=ParamFinal.correct_with_B F A (FaceCost.width (sites raw b)) hg hn hb
  rw [←input] at q
  have tq : (ParamFinal.tau F).val i=tolerance F A:=congrArg Prod.snd q
  have pos : 0<(ParamFinal.tau F).val i:=tq.symm ▸ ht
  let p:=(SitePrecision.parameters F).val i
  have ⟨eq,ps,pt⟩:=SitePrecision.parameters_val F i pos
  change (∀ y∈LastSites.move.val ((p.1,p.2),ms,xs),good y) ∧ _
  exact LastSites.final_positions A F p.1 p.2 ms xs ps pt ht hm hx (eq.trans q) mEq xEq

open MeasureTheory in
theorem positivity {raw : List GridEdgeListProducer.Arc} (A : Template raw) (F : Constants)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Valid F ν μ) (degree : SingleConstruction.Degree raw) (simple : SingleConstruction.Simple raw)
    (v : Fin (GridSparseLabels.names raw).length) :
    0<(sites raw (bound F raw)).length ∧ 0<beta F raw ∧ 0<tolerance F A := by
  obtain ⟨hb,_,b,_⟩:=V.block raw A degree simple v
  let q : Probability.Cells A.D:=.inl ⟨v,Probability.marked A.D A.contacts v⟩
  have x:Fin (sites raw (bound F raw)).length:=(chart A b q).vertex 0
  have c:0<count A (bound F raw):=Fintype.card_pos_iff.mpr ⟨⟨b,q⟩⟩
  have d:=V.density_pos
  refine ⟨Nat.zero_lt_of_lt x.isLt,hb,?_⟩
  unfold tolerance
  exact div_pos hb (by positivity)

end MostLikelyDelaunay.SiteFinish
