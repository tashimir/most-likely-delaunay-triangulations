-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.ProbMode
import MostLikelyDelaunay.DecoderEncoding
import MostLikelyDelaunay.DecoderOracle
import MostLikelyDelaunay.Reduction

namespace MostLikelyDelaunay.ProbReply
open ProbMode DecoderEncoding
open MeasureTheory DecoderOracle DecoderFaces DecoderBits Reduction

theorem iff_best {Ω Y : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (f : Ω→Y) {c : ℝ} (hc : 0≤c)
    {top : Y} (best : UnitScale.IsMode ρ f top) (out : Y) :
    Qualified ρ c f out ↔ c*ρ.real (f ⁻¹' {top})≤ρ.real (f ⁻¹' {out}) :=
  ⟨fun h=>h top,fun h y=>(mul_le_mul_of_nonneg_left (best y) hc).trans h⟩

theorem realized {Ω Y : Type*} [MeasurableSpace Ω] [Finite Y] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω→Y) {t : Y} {c : ℝ} (hc : 0<c) (qualified : Qualified μ c f t) :
    ∃ x,f x=t := by
  classical
  by_contra miss
  have none : f ⁻¹' {t}=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx=> miss ⟨x,hx⟩)
  have null (y : Y) : μ (f ⁻¹' {y})=0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (by
    have bound:=qualified y
    rw [none,measureReal_empty] at bound
    exact le_antisymm (le_of_not_gt (fun p => (not_lt_of_ge bound) (mul_pos hc p))) measureReal_nonneg)
  have whole : (⋃ y : Y, f ⁻¹' {y})=Set.univ := Set.eq_univ_iff_forall.mpr (fun x=>Set.mem_iUnion.mpr ⟨f x,rfl⟩)
  have := measure_iUnion_null null
  simp [whole] at this

theorem qualified_encoding {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] (y : Fin n→GridCurves.Point)
    {c : ℝ} (hc : 0<c) {T : Faces n} (qualified : Qualified (Measure.pi (fun _ : Fin n=>ν)) c (observed y) T) :
    ∃ fs : List Face,faceSet fs=T.map (carry (number n)) ∧ fs.length=T.card ∧ fs.length≤n.choose 3 ∧
      ∀ f∈fs,∀ x∈labels f,x<n := by
  classical
  obtain ⟨x,eq⟩:=ProbReply.realized (Measure.pi (fun _ : Fin n=>ν)) (observed y) hc qualified
  apply encoding T
  intro F h
  rw [←eq] at h
  unfold observed LocalFaces.labelledTriangles at h
  exact (Finset.mem_filter.mp h).2.1

end MostLikelyDelaunay.ProbReply
