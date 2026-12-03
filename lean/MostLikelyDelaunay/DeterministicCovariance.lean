-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.DeterministicTheorems
import MostLikelyDelaunay.WitnessGaussian

namespace MostLikelyDelaunay.DeterministicCovariance
open MeasureTheory ClassesNative MachineModel OneCallDecision Relative
open DeterministicClass DeterministicSolver DeterministicTheorems

theorem covariance_np_eq_p (M : ℂ ≃L[ℝ] ℂ) (hard : NativeHard basis yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p →
      Approximates (PlanarGaussian.law.map M) (fun _=>c) p → NativeNP=NativeP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p →
      Approximates (PlanarGaussian.law.map M) (fraction ε) p → NativeNP=NativeP) ∧
    (Scheme (PlanarGaussian.law.map M) → NativeNP=NativeP) := by
  obtain ⟨_,rot,⟨f,G,mf,nonneg,cap,pdf⟩,tail⟩:=WitnessGaussian.gaussian_elliptic
  exact elliptic_np_eq_p M PlanarGaussian.law rot mf nonneg cap pdf tail hard

theorem covariance_unless_p_eq_np (M : ℂ ≃L[ℝ] ℂ) (hard : NativeHard basis yes)
    (separate : NativeNP≠NativeP) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p → ¬Approximates (PlanarGaussian.law.map M) (fun _=>c) p) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p → ¬Approximates (PlanarGaussian.law.map M) (fraction ε) p) ∧
    ¬Scheme (PlanarGaussian.law.map M) :=
  let h:=covariance_np_eq_p M hard
  unless_p_eq_np h.1 h.2.1 separate

end MostLikelyDelaunay.DeterministicCovariance
