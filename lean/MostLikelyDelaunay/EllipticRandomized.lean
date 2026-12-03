-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.EllipticHardness
import MostLikelyDelaunay.RandomizedCollapse
import MostLikelyDelaunay.Recovery

namespace MostLikelyDelaunay.EllipticRandomized
open MeasureTheory ClassesNative Classes MachineModel ClassesEncoding
open OneCallDecision FairCoins Relative SingleSchedule EllipticLaw

theorem from_certificate (ν : Measure ℂ) [IsProbabilityMeasure ν] (rate : ℕ→ℝ)
    (pos : ∀ n,0≤rate n) {F : Constants} {k C d : ℕ} (red : ReductionAt ν rate F k C d)
    (p : Coded.Algorithm) (good : RandomizedGuarantee.Guarantee ν rate p)
    (hard : NativeHard basis yes) : NativeNP=NativeRP := by
  let i : GraphCode:=⟨F,k,p⟩
  apply ClassesNative.collapse basis yes hard RandomizedCollapse.compilation i
  · exact fun x no t=>never F k (Coded.solver p) x no (List.ofFn t)
  · exact Randomized.often ν _ F k C d red _ ((RandomizedGuarantee.guarantee_iff ν _ pos p).1 good)

theorem randomized (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (rot : RotationInvariant ν)
    {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ} (cap : ∀ x,f x≤G)
    (pdf : projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (hard : NativeHard basis yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,RandomizedGuarantee.Guarantee (ν.map M) (fun _=>c) p → NativeNP=NativeRP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,RandomizedGuarantee.Guarantee (ν.map M) (fraction ε) p → NativeNP=NativeRP) := by
  let : IsProbabilityMeasure (ν.map M) := (Measure.isProbabilityMeasure_map_iff M.continuous.measurable.aemeasurable).mpr inferInstance
  obtain ⟨F,constant,decay⟩:=EllipticHardness.elliptic_reductions M ν rot mf nonneg cap pdf tail
  constructor
  · intro c h hc p good
    obtain ⟨_,_,_,red⟩:=constant c h hc
    exact from_certificate _ _ (fun _=>h.le) red p good hard
  · intro ε h he p good
    obtain ⟨_,_,_,red⟩:=decay ε h he
    exact from_certificate _ _ (fun _=>(Real.rpow_pos_of_pos (by norm_num) _).le) red p good hard

end MostLikelyDelaunay.EllipticRandomized
