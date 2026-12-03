-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTriangleMap
import MostLikelyDelaunay.HullCapIntegral

namespace MostLikelyDelaunay.HullCubeAssembly
open MeasureTheory Set IncirclePolynomial HullCubature HullTriangleMap

def pack (x y : Point) : Fin 4 → ℝ := ![x.1,x.2,y.1,y.2]

private theorem continuous_pack : Continuous (fun z : Point×Point=>pack z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [pack]
    <;> fun_prop

noncomputable def pairMeasure : Measure Point := volume.restrict square

private theorem pair_eq : pairMeasure=coordinate.prod coordinate := by
  unfold pairMeasure square coordinate
  rw [Measure.prod_restrict,Measure.volume_eq_prod]

theorem pack_preserves :
    MeasurePreserving (fun z:Point×Point=>pack z.1 z.2) (pairMeasure.prod pairMeasure) box := by
  let : IsProbabilityMeasure coordinate := ⟨by simp [coordinate,Real.volume_Icc]⟩
  refine ⟨continuous_pack.measurable,?_⟩
  unfold box
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply continuous_pack.measurable (MeasurableSet.univ_pi hs)]
  have eq : (fun z:Point×Point=>pack z.1 z.2) ⁻¹' (univ.pi s) =
      (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) := by
    ext z
    change (∀ i∈(univ:Set (Fin 4)),pack z.1 z.2 i∈s i) ↔ _
    simp only [mem_univ,true_implies,mem_prod]
    constructor
    · intro h;exact ⟨⟨h 0,h 1⟩,h 2,h 3⟩
    · rintro ⟨⟨h0,h1⟩,h2,h3⟩ i
      fin_cases i <;> assumption
  rw [eq,pair_eq,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod]
  simp [Fin.prod_univ_succ,mul_assoc]

theorem iterated (g : (Fin 4 → ℝ)→ℝ) (hg : Continuous g) :
    (∫ z,g z ∂box)=∫ x in square,∫ y in square,g (pack x y) := by
  have mp:=pack_preserves
  let : IsFiniteMeasure pairMeasure := by
    rw [pair_eq]
    let : IsProbabilityMeasure coordinate := ⟨by simp [coordinate,Real.volume_Icc]⟩
    infer_instance
  rw [←mp.map_eq,integral_map mp.measurable.aemeasurable hg.aestronglyMeasurable]
  apply integral_prod
  rw [pairMeasure,Measure.prod_restrict,←Measure.volume_eq_prod]
  exact (hg.comp continuous_pack).continuousOn.integrableOn_compact
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))

end MostLikelyDelaunay.HullCubeAssembly
