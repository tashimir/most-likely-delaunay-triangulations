-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.OracleAssembly
import MostLikelyDelaunay.NativeRandomized
import MostLikelyDelaunay.GraphFaces
import MostLikelyDelaunay.GraphLimits
import MostLikelyDelaunay.CoinsReplyGuard
import MostLikelyDelaunay.Fusion
import MostLikelyDelaunay.EmptyGraph
import MostLikelyDelaunay.GuardNative

namespace MostLikelyDelaunay.CollapseCompiler
open Classes ClassesEncoding ClassesNative WordKernel MachineModel
open OracleAssembly FairCoins

theorem one_graph_decider (i : GraphCode) (hard : NativeHard basis OneCallDecision.yes)
    (pre : ∃ p,GeometryCode i.constants i.degree p)
    (post : ∃ v,ReplyCode i.constants i.degree v)
    (never : ∀ x,¬OneCallDecision.yes x → ∀ t,(basis.graph i).accept x t=false)
    (often : ∀ x,OneCallDecision.yes x → TwoThirds (fun t=>(basis.graph i).accept x t=true)) :
    NativeNP=NativeRP := by
  obtain ⟨p,prepare⟩:=pre
  obtain ⟨v,check⟩:=post
  apply Set.Subset.antisymm _ nativeRP_subset_nativeNP
  intro L membership
  obtain ⟨f,same⟩:=hard L membership
  obtain ⟨q,trial⟩:=ImplementationBoundary.compile_map f i (wrapper i p v) (fun x r _=>
    wrapper_exact i p v _ r (prepare _ (f.property x)) (check _ (f.property x)))
  refine ⟨q,trial.transfer ⟨?_,?_⟩⟩
  · intro x hx t
    exact never _ (fun w=>hx ((same x).2 w)) t
  · intro x hx
    exact half_of_twoThirds (often _ ((same x).1 hx))

open MeasureTheory Relative

theorem native_collapse_of_programs (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (p : Coded.Algorithm) (approx : RandomizedGuarantee.Guarantee ν (fraction ε) p)
    (hard : NativeHard basis OneCallDecision.yes)
    (geometry : ∀ F d,∃ m,GeometryCode F d m)
    (checker : ∀ F d,∃ m,GuardNative.ValidReplyCode F d m) :
    NativeNP=NativeRP :=
  Collapse.word_machine_np_eq_rp ν hm pos upper radial density tail hε lε p approx hard
    (GuardNative.compilation_of_geometry_and_valid_replies geometry checker)

end MostLikelyDelaunay.CollapseCompiler
