-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.NumericScale

namespace MostLikelyDelaunay.NumericFinish

open NumericScale WordMachine TMCall
open ParamArithmetic ParamSchedule ParamBinary ScheduleParams
open SingleSchedule FaceCost FaceCost.Code
open scoped ParamArithmetic

def exponent (F : Constants) : Code ScheduleParams.Input ℕ :=
  let B:=mulN (constC 100) (addN bits (constC 1))
  let BR:=addN (sIndex F) (constC 2)
  let BT:=addN (addN cap (compose inverseLog (tau F))) (constC 1)
  addN (addN (addN (addN (addN B B) BR) BR) BT) (constC 10)

theorem sig_eq (F : Constants) (i : ScheduleParams.Input) :
    (sig F).val i = (1/2:ℚ)^((exponent F).val i) :=
  rationalPower_val ..

theorem exponent_polynomial (F : Constants) : ∃ A d : ℕ, ∀ i : ScheduleParams.Input,
    (exponent F).val i ≤ A*(width i+1)^d := by
  obtain ⟨A,d,h⟩ := (exponent F).cap.power
  refine ⟨A,d,fun i=>?_⟩
  have bound := ((exponent F).valid i).trans (h (width i))
  change (exponent F).val i + 1 + _ ≤ _ at bound
  omega

def unscaled (F : Constants) (e : RepeatedMachine.Early) : List GridCurves.Point :=
  let p:=(RepeatedMachine.parameters F e).val
  let marks:=(RepeatedMachine.tables e).val.2
  let shifted:=GeometryFieldCost.code.val (e.geo.2,marks,p.1)
  GenericPlacement.place ∅ (p.1*p.2/32) shifted

theorem finish_sites (F : Constants) (e : RepeatedMachine.Early) :
    (RepeatedMachine.finish F e).val.1 =
      (unscaled F e).map (GenericCentres.rescale ((sig F).val (RepeatedMachine.paramInput e))) := by
  let p:=(RepeatedMachine.parameters F e).val
  let marks:=(RepeatedMachine.tables e).val.2
  exact StabilityJitterBits.value
    (GeometryFieldCost.code.val (e.geo.2,marks,p.1)) p.1 p.2

theorem scale_sign (q : ℚ) (e : ℕ) :
    ((q*2^e).num<0) ↔ q.num<0 := by
  simp only [← not_le, Rat.num_nonneg]
  rw [mul_nonneg_iff_of_pos_right (by positivity)]

theorem coordinate (F : Constants) (i : ScheduleParams.Input)
    (q : ℚ) (o : Word) :
    let e:=(exponent F).val i
    Contract (fromStacks scaleLoop) (2*e)
      (tapes q (List.replicate e true) o) (tapes (q / (sig F).val i) [] o) ∧
      ((q / (sig F).val i).num < 0 ↔ q.num < 0) := by
  intro e
  have eq : q / (sig F).val i = q*2^e := by
    rw [sig_eq]
    simp [div_eq_mul_inv,e]
  rw [eq]
  exact ⟨by simpa only [List.length_replicate] using exact_scale q (List.replicate e true) o,
    scale_sign q e⟩

end MostLikelyDelaunay.NumericFinish
