-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.VaryingBudget
import MostLikelyDelaunay.AmpAllFinish

namespace MostLikelyDelaunay.VaryingMachine
open LayoutCode BinaryOps SiteFractions SiteFields
open VaryingBudget VaryingPlacement WordMachine

abbrev Data := Sizes × ℚ × List RawMark × List XY

def compiled : Op Data (List XY) :=
  let σ:=(fst.comp VaryingBudget.program).R.R.comp RationalMachine.physical
  let τ:=snd.L.comp RationalMachine.physical
  ((σ.pair τ).pair snd.R).comp AmpAllFinish.move

attribute [local irreducible] CellJitterAll.sites SiteFields.machineCode
  GeometryFieldCost.code StabilityJitterBits.code GenericCentres.centres
  VaryingBudget.program

private theorem outputs (σ τ : Frac) (ms : List RawMark) (xs : List XY)
    (hs : proper σ) (ht : proper τ) (sp : 0<val σ)
    (hm : ∀ m∈ms,validMark m) (hx : ∀ x∈xs,good x) :
    let ys:=AmpAllFinish.move.val ((σ,τ),ms,xs)
    (∀ y∈ys,good y) ∧ ys.map xy=GeometryMarkedProgram.program.val ((xs.map xy,ms.map mark,val σ),val τ) :=by
  obtain ⟨e,g⟩:=values σ ms xs hs hm hx
  obtain ⟨a,b⟩:=CellJitterAll.computed (machineCode.val ((σ,ms),xs)) σ τ g hs ht sp
  change (∀ p∈CellJitterAll.sites.val (machineCode.val ((σ,ms),xs),σ,τ),good p) ∧ _
  refine ⟨a,b.trans ?_⟩
  change GenericCentres.centres (val σ) (val τ) ((machineCode.val ((σ,ms),xs)).map xy)=
    StabilityJitterBits.code.val (GeometryFieldCost.code.val (xs.map xy,ms.map mark,val σ),val σ,val τ)
  rw [e]
  exact (StabilityJitterBits.value ..).symm

theorem emits (B R T : ℕ) (τ : ℚ) (ms : List RawMark) (xs : List XY)
    (hm : ∀ m∈ms,validMark m) (hx : ∀ x∈xs,good x) {n : ℕ} (p : Fin n→GridCurves.Point)
    (input : xs.map xy=List.ofFn p) :
    let s:=StabilityPrecision.dyadic B (R+2) T
    ∃ ys : List XY, (execute compiled.tm (enc ((B,R,T),τ,ms,xs)) []).val=enc ys ∧
      (∀ y∈ys,good y) ∧ ys.map xy=List.ofFn (centres p (ms.map mark) s τ) :=by
  intro s
  refine ⟨_,compiled.run _,?_⟩
  have same : compiled.val ((B,R,T),τ,ms,xs)=AmpAllFinish.move.val
      ((SiteRead.fraction s,SiteRead.fraction τ),ms,xs) :=by
    change AmpAllFinish.move.val
      ((SiteRead.fraction ((VaryingBudget.program.val (B,R,T)).2.2),SiteRead.fraction τ),ms,xs)=_
    rw [show (VaryingBudget.program.val (B,R,T)).2.2=s from congrArg (fun z : ℚ × ℚ × ℚ=>z.2.2) (evaluated B R T)]
  rw [same]
  have hs:=SiteRead.reads s
  have ht:=SiteRead.reads τ
  have sp:0<s :=by dsimp [s,StabilityPrecision.dyadic]; positivity
  obtain ⟨good,eqn⟩:=outputs (SiteRead.fraction s) (SiteRead.fraction τ)
    ms xs hs.1 ht.1 (hs.2.symm ▸ sp) hm hx
  refine ⟨good,eqn.trans ?_⟩
  rw [hs.2,ht.2,input]
  change StabilityJitterBits.code.val
    (GeometryFieldCost.code.val (List.ofFn p,ms.map mark,s),s,τ)=_
  rw [GeometryFieldCost.evaluated,List.map_ofFn]
  exact StabilityJitterBits.indexed ..

theorem bit_time : ∃ C k : ℕ,∀ w : Word,
    (execute compiled.tm w []).val.length+(execute compiled.tm w []).cost≤C*(w.length+1)^k :=by
  obtain ⟨c,k,h⟩:=WordMachine.cost compiled.tm
  exact ⟨c,k,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.VaryingMachine
