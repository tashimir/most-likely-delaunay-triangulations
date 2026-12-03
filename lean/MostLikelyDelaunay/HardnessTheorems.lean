-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.HardnessSearch
import MostLikelyDelaunay.SearchGaussian
import MostLikelyDelaunay.SearchElliptic

namespace MostLikelyDelaunay.HardnessTheorems
open MeasureTheory ClassesNative HardnessCore HardnessSearch
open Relative (fraction)

theorem fraction_pos (ε : ℝ) (n : ℕ) : 0<fraction ε n :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem fraction_le_one (ε : ℝ) (n : ℕ) : fraction ε n≤1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))

theorem radial_mode_search_np_hard (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm))
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) : SearchHard (ModeSearch ν) := by
  obtain ⟨F,k,s,t,g⟩:=SearchRadial.exact_mode_modal ν hm pos upper radial density tail
  exact mode_search_hard s t g hard

theorem constant_factor_search_np_hard (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {c : ℝ} (hc : 0<c) (lc : c≤1)
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) : SearchHard (Search ν (fun _=>c)) := by
  obtain ⟨F,k,s,t,g⟩:=SearchRadial.constant_factor ν hm pos upper radial density tail hc lc
  exact search_hard (fun _=>hc) (fun _=>lc) s t g hard

theorem decaying_factor (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) : SearchHard (Search ν (fraction ε)) := by
  obtain ⟨F,k,s,t,g⟩:=SearchRadial.decaying_factor ν hm pos upper radial density tail hε lε
  exact search_hard (fraction_pos ε) (fraction_le_one ε) s t g hard

theorem gaussian_mode_search_np_hard (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (ModeSearch PlanarGaussian.law) := by
  obtain ⟨F,k,s,t,g⟩:=SearchGaussian.exact_mode_modal
  exact mode_search_hard s t g hard

theorem gaussian_factor {c : ℝ} (hc : 0<c) (lc : c≤1)
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (Search PlanarGaussian.law (fun _=>c)) := by
  obtain ⟨F,k,s,t,g⟩:=SearchGaussian.constant_factor hc lc
  exact search_hard (fun _=>hc) (fun _=>lc) s t g hard

theorem gaussian_half (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (Search PlanarGaussian.law (fun _=>1/2)) :=
  gaussian_factor (by norm_num) (by norm_num) hard

theorem gaussian_decaying {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (Search PlanarGaussian.law (fraction ε)) := by
  obtain ⟨F,k,s,t,g⟩:=SearchGaussian.decaying_factor hε lε
  exact search_hard (fraction_pos ε) (fraction_le_one ε) s t g hard

theorem elliptic_mode_search_np_hard (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (rot : EllipticLaw.RotationInvariant ν)
    {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ} (cap : ∀ x,f x≤G)
    (pdf : EllipticLaw.projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm))
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (ModeSearch (ν.map M)) ∧
    (∀ c : ℝ, 0<c → c≤1 → SearchHard (Search (ν.map M) (fun _=>c))) ∧
    (∀ ε : ℝ, 0<ε → ε<1 → SearchHard (Search (ν.map M) (fraction ε))) := by
  have : IsProbabilityMeasure (ν.map M) :=
    (Measure.isProbabilityMeasure_map_iff M.continuous.measurable.aemeasurable).mpr inferInstance
  obtain ⟨F,k,s,t,g⟩:=SearchElliptic.exact_mode M ν rot mf nonneg cap pdf tail
  obtain ⟨F',constant,decay⟩:=SearchElliptic.constant_and_decaying_factors M ν rot mf nonneg cap pdf tail
  refine ⟨mode_search_hard s t g hard,fun c hc lc=>?_,fun ε hε lε=>?_⟩
  · obtain ⟨k',s',t',g'⟩:=constant c hc lc
    exact search_hard (fun _=>hc) (fun _=>lc) s' t' g' hard
  · obtain ⟨k',s',t',g'⟩:=decay ε hε lε
    exact search_hard (fraction_pos ε) (fraction_le_one ε) s' t' g' hard

end MostLikelyDelaunay.HardnessTheorems
