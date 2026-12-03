-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ReplyMachine
import MostLikelyDelaunay.Trials
import MostLikelyDelaunay.AmpAllCode
import MostLikelyDelaunay.CellHalting

namespace MostLikelyDelaunay.RandomizedCollapse
open MeasureTheory ClassesNative Classes MachineModel ClassesEncoding
open OneCallDecision FairCoins Relative WordMachine WordKernel
open SingleSchedule ReplyMachine TMTable

theorem compilation : Compilation basis :=
  AmpAllCode.compilation_of_reply (fun F d=>⟨verifier F d,reply_code F d⟩)

theorem verifier_halts (F : Constants) (d : ℕ) :
    let R:=CellHalting.routine (verifier F d)
    ∃ C k : ℕ,∀ w r : WordMachine.Word,Legal w →
    ∃ (steps : ℕ) (last : Config R.s),steps≤C*(w.length+r.length+1)^k ∧
      Runs R.control steps (start (TMTable.compile R.control 0) w r) last ∧
      R.control (key last)=none ∧ last.outRev.reverse=
      [(decideReply (decode w).val.1 (decode w).val.2 (RepeatedConstruction.prepare F d (decode w).val.1).val.2 (FaceWire.decode r).val).val] := by
  obtain ⟨C,k,run⟩:=CellHalting.polynomial_steps (verifier F d)
  refine ⟨C,k,?_⟩
  intro w r hw
  obtain ⟨n,z,cap,path,halt,out⟩:=run w r
  exact ⟨n,z,cap,path,halt,out.trans (exact_word F d w r hw)⟩

theorem native_graph_decider (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (p : Coded.Algorithm) (approx : RandomizedGuarantee.Guarantee ν (fraction ε) p)
    (source : MachineModel.MapCode) : ∃ j : WordCode,
    (∀ x,¬yes (((basis.toGraph source).run x).val) → ∀ t,(wordKernel j).accept x t=false) ∧
    (∀ x,yes (((basis.toGraph source).run x).val) → TwoThirds (fun t=>(wordKernel j).accept x t=true)) := by
  obtain ⟨i,no,ok⟩:=Collapse.independent_set_decider ν hm pos upper radial density tail hε lε p approx
  obtain ⟨j,same⟩:=compilation source i
  exact ⟨j,fun x hx=>Trials.negative same x (no _ hx),
    fun x hx=>(Trials.success same x).1 (ok _ hx)⟩

theorem decaying_np_eq_rp (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (p : Coded.Algorithm) (approx : RandomizedGuarantee.Guarantee ν (fraction ε) p)
    (hard : NativeHard basis yes) : NativeNP=NativeRP :=
  Collapse.word_machine_np_eq_rp ν hm pos upper radial density tail hε lε p approx hard compilation

theorem constant_np_eq_rp (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {c : ℝ} (hc : 0<c) (lc : c≤1)
    (p : Coded.Algorithm) (approx : RandomizedGuarantee.Guarantee ν (fun _=>c) p)
    (hard : NativeHard basis yes) : NativeNP=NativeRP := by
  obtain ⟨F,k,C,d,red⟩:=constant_factor ν hm pos upper radial density tail hc lc
  let i : GraphCode:=⟨F,k,p⟩
  apply ClassesNative.collapse basis yes hard compilation i
  · exact fun x no t=>never F k (Coded.solver p) x no (List.ofFn t)
  · exact Randomized.often ν _ F k C d red _ ((RandomizedGuarantee.guarantee_iff ν _ (fun _=>hc.le) p).1 approx)

end MostLikelyDelaunay.RandomizedCollapse
