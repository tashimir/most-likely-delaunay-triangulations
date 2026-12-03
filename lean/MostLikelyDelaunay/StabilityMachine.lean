-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.StabilityConstants

namespace MostLikelyDelaunay.StabilityMachine
open LayoutCode SiteFractions SiteFields WordMachine
open VaryingPlacement StabilityConstants

def stability : Op VaryingMachine.Data ((ℚ × ℚ × ℚ) × List XY) :=
  (fst.comp VaryingBudget.program).pair VaryingMachine.compiled

attribute [local irreducible] CellJitterAll.sites SiteFields.machineCode
  GeometryFieldCost.code StabilityJitterBits.code GenericCentres.centres
  VaryingBudget.program VaryingMachine.compiled

private theorem split (x : VaryingMachine.Data) :
    stability.val x=(VaryingBudget.program.val x.1,VaryingMachine.compiled.val x) := rfl

theorem prints (B R T : ℕ) (τ : ℚ) (ms : List RawMark) (xs : List XY)
    (hm : ∀ m∈ms,validMark m) (hx : ∀ x∈xs,good x) {n : ℕ} (p : Fin n→GridCurves.Point)
    (input : xs.map xy=List.ofFn p) :
    ∃ ys : List XY,
      (execute stability.tm (enc ((B,R,T),τ,ms,xs)) []).val=enc ((rStar B,constP B,scale B R T),ys) ∧
      (∀ y∈ys,good y) ∧ ys.map xy=List.ofFn (centres p (ms.map mark) (scale B R T) τ) := by
  obtain ⟨ys,e,g,c⟩:=VaryingMachine.emits B R T τ ms xs hm hx p input
  refine ⟨ys,?_,g,c⟩
  have h:=VaryingMachine.compiled.run ((B,R,T),τ,ms,xs)
  rw [e] at h
  have q : VaryingBudget.program.val (B,R,T)=(rStar B,constP B,scale B R T) :=
    VaryingBudget.evaluated B R T
  rw [stability.run,split]
  exact congrArg₂ CompilePair.pairWord (congrArg enc q) h.symm

theorem bit_time : ∃ C k : ℕ,∀ w : Word,
    (execute stability.tm w []).val.length+(execute stability.tm w []).cost≤C*(w.length+1)^k := by
  obtain ⟨c,k,h⟩:=WordMachine.cost stability.tm
  exact ⟨c,k,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.StabilityMachine
