-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SiteWidth
import MostLikelyDelaunay.SiteBudget
import MostLikelyDelaunay.SitePowers
import MostLikelyDelaunay.MarkAxis
import MostLikelyDelaunay.ScheduleHeader

namespace MostLikelyDelaunay.SitePrecision
open LayoutCode BinaryOps SiteFractions SingleSchedule ParamSchedule
open ParamFinal
open scoped ParamArithmetic

private def M : Op Input ℕ := snd.L
private def nSites : Op Input ℕ := snd.R.L
private def B : Op Input ℕ := snd.R.R.L
private def bound : Op Input ℕ := snd.R.R.R
private def marginOp (F : Constants) : Op ℕ (ℕ×ℕ) :=
  ⟨(margin F).val,(ScheduleMachine.marginN F).machine,(ScheduleMachine.marginN F).correct⟩
private def idx (F : Constants) : Op (ℕ×ℕ) ℕ :=
  ⟨(indexCode F).val,(ScheduleHeader.tailIndex F).machine,(ScheduleHeader.tailIndex F).correct⟩

def tolerance (F : Constants) : Op Input Frac :=
  let m:=fst.comp (marginOp F)
  let numerator:=m.L.comp MarkAxis.binary
  let d:=mnum native (m.R.comp MarkAxis.binary) (konst (N.mk (16*F.density)))
  let dm:=mnum native d (M.comp MarkAxis.binary)
  let den:=mnum native dm (M.comp (SitePowers.power 2 (by decide)))
  (numerator.pair (konst (N.mk 0))).pair den

theorem tol_val (F : Constants) (x : Input) :
    val ((tolerance F).val x)=(tau F).val x := by
  obtain ⟨m,M,n,B,c⟩:=x
  let a:=((margin F).val m).1
  let d:=((margin F).val m).2
  change ((a:ℚ)-0)/((d*(16*F.density)*M*2^M:ℕ):ℚ)=
    ((a:ℚ)/d)/(16*(F.density:ℚ)*M*(ParamBinary.rationalPower 2).val M)
  rw [ParamBinary.rationalPower_val]
  push_cast
  ring

theorem tol_ok (F : Constants) (x : Input) (h:0<(tau F).val x) : proper ((tolerance F).val x) := by
  intro z
  have e:=tol_val F x
  rw [val,z,Nat.cast_zero,div_zero] at e
  exact (ne_of_gt h) e.symm

private def times100 : Op ℕ ℕ :=
  let t:=CompileCutoff.times (CompileStructural.fixed CompileUnary.tally
    CompileUnary.tally 100) (CompileStructural.identity CompileUnary.tally)
  ⟨fun n=>100*n,t.machine,t.correct⟩

def exponent (F : Constants) : Op Input ℕ :=
  let bits:=(B.add (konst 1)).comp times100
  let cut:=((fst.pair nSites).comp (idx F)).add (konst 2)
  let b:=(bound.add ((tolerance F).comp SiteWidth.invlog)).add (konst 1)
  (((((bits.add bits).add cut).add cut).add b).add (konst 10))

def sigma (F : Constants) : Op Input Frac :=
  let bottom:=(exponent F).comp (SitePowers.power 2 (by decide))
  ((konst (N.mk 1)).pair (konst (N.mk 0))).pair bottom

theorem sig_val (F : Constants) (x : Input) (h : 0<(tau F).val x) :
    proper ((sigma F).val x) ∧ val ((sigma F).val x)=(sig F).val x := by
  let E:=(exponent F).val x
  have ok:proper ((sigma F).val x):=pow_ne_zero E (by decide : (2:ℕ)≠0)
  refine ⟨ok,?_⟩
  change ((1:ℚ)-0)/((2^E:ℕ):ℚ)=_
  rw [sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  change 1/(2:ℚ)^E=(ParamBinary.rationalPower (1/2)).val _
  rw [ParamBinary.rationalPower_val,div_pow,one_pow]
  apply congrArg (fun e : ℕ=>1/(2:ℚ)^e)
  let i:=((ParamSchedule.indexCode F).val (x.1,x.2.2.1))+2
  let bits:=100*(x.2.2.2.1+1)
  change bits+bits+i+i+(x.2.2.2.2+SiteWidth.invlog.val ((tolerance F).val x)+1)+10=
    bits+bits+i+i+(x.2.2.2.2+Nat.clog 2 (RationalClearance.height ((tau F).val x)⁻¹)+1)+10
  rw [SiteWidth.logarithm _ (tol_ok F x h),tol_val]

def parameters (F : Constants) : Op Input (Frac×Frac) := (sigma F).pair (tolerance F)
theorem parameters_val (F : Constants) (x : Input) (h:0<(tau F).val x) :
    let out:=(parameters F).val x
    (val out.1,val out.2)=(process F).val x ∧ proper out.1 ∧ proper out.2 :=
  ⟨Prod.ext (sig_val F x h).2 (tol_val F x),(sig_val F x h).1,tol_ok F x h⟩

end MostLikelyDelaunay.SitePrecision
