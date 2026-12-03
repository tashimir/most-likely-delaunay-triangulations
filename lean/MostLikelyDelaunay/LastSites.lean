-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellJitter
import MostLikelyDelaunay.SiteFields
import MostLikelyDelaunay.SingleGuard
import MostLikelyDelaunay.CoordinateWriter

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
namespace MostLikelyDelaunay.LastSites
open LayoutCode SiteFractions SiteFields
open SingleSchedule CandidateTemplate Enumerated

abbrev Input := (Frac×Frac) × (List RawMark×List XY)
def move : Op Input (List XY) :=
  let shifted:=((fst.L.pair snd.L).pair snd.R).comp machineCode
  (shifted.pair fst).comp CellJitter.sites

attribute [local irreducible] CellJitter.sites SiteFields.machineCode GeometryFieldCost.code
  StabilityJitterBits.code GenericCentres.centres SingleGuard.sigma SingleGuard.cent
  Enumerated.sites GeometryMarked.marks

theorem acts (σ τ : Frac) (ms : List RawMark) (xs : List XY)
    (hs : proper σ) (ht : proper τ) (sp : 0<val σ) (tp : 0<val τ)
    (hm : ∀ m∈ms,validMark m) (hx : ∀ x∈xs,good x) :
    let ys:=move.val ((σ,τ),ms,xs)
    (∀ y∈ys,good y) ∧ ys.map xy=
    GeometryMarkedProgram.program.val ((xs.map xy,ms.map mark,val σ),val τ) := by
  obtain ⟨e,g⟩:=values σ ms xs hs hm hx
  obtain ⟨a,b⟩:=CellJitter.computed (machineCode.val ((σ,ms),xs)) σ τ g hs ht sp tp
  change (∀ p∈CellJitter.sites.val (machineCode.val ((σ,ms),xs),σ,τ),good p) ∧ _
  refine ⟨a,b.trans ?_⟩
  change GenericCentres.centres (val σ) (val τ) ((machineCode.val ((σ,ms),xs)).map xy)=
    StabilityJitterBits.code.val (GeometryFieldCost.code.val (xs.map xy,ms.map mark,val σ),val σ,val τ)
  rw [e]
  exact (StabilityJitterBits.value ..).symm

theorem final_positions {raw : List GridEdgeListProducer.Arc} (A : Template raw) (F : Constants)
    (σ τ : Frac) (ms : List RawMark) (xs : List XY) (hs : proper σ) (ht : proper τ)
    (tp : 0<tolerance F A) (hm : ∀ m∈ms,validMark m) (hx : ∀ x∈xs,good x)
    (prec : (val σ,val τ)=(SingleGuard.sigma raw (bound F raw) (index F raw) (tolerance F A),tolerance F A))
    (mEq : ms.map mark=GeometryMarked.marks A (bound F raw))
    (xEq : xs.map xy=sites raw (bound F raw)) :
    let ys:=move.val ((σ,τ),ms,xs)
    (∀ y∈ys,good y) ∧ ys.map xy=List.ofFn (SingleGuard.geometric A F).centres := by
  have hσ:=congrArg Prod.fst prec
  have hτ:=congrArg Prod.snd prec
  dsimp only [Prod.fst,Prod.snd] at hσ hτ
  obtain ⟨a,b⟩:=acts σ τ ms xs hs ht
    (hσ.symm ▸ SingleGuard.positive raw (bound F raw) (index F raw) (tolerance F A)) (hτ.symm ▸ tp) hm hx
  refine ⟨a,b.trans ?_⟩
  rw [xEq,mEq,hσ,hτ]
  exact SingleGuard.coordinates A (bound F raw) (index F raw) (tolerance F A)

end MostLikelyDelaunay.LastSites
