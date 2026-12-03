-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.DecoderOracle
import MostLikelyDelaunay.Reduction

namespace MostLikelyDelaunay.DecoderEncoding
open MeasureTheory DecoderOracle DecoderFaces DecoderBits Reduction

theorem realized {Ω Y : Type*} [MeasurableSpace Ω] [Finite Y] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω→Y) {t : Y} (modal : UnitScale.IsMode μ f t) :
    ∃ x,f x=t := by
  classical
  by_contra miss
  have none : f ⁻¹' {t}=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx=> miss ⟨x,hx⟩)
  have null (y : Y) : μ (f ⁻¹' {y})=0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (by
    have bound:=modal y
    rw [none,measureReal_empty] at bound
    exact le_antisymm bound measureReal_nonneg)
  have whole : (⋃ y : Y, f ⁻¹' {y})=Set.univ := Set.eq_univ_iff_forall.mpr (fun x=>Set.mem_iUnion.mpr ⟨f x,rfl⟩)
  have := measure_iUnion_null null
  simp [whole] at this

theorem encoding {n : ℕ} (T : Faces n) (tri : ∀ F∈T,F.card=3) :
    ∃ fs : List Face,faceSet fs=T.map (carry (number n)) ∧ fs.length=T.card ∧ fs.length≤n.choose 3 ∧
      ∀ f∈fs,∀ x∈labels f,x<n := by
  classical
  have chooseFace (F : {F // F∈T}) : ∃ p : Fin n×Fin n×Fin n,F.val={p.1,p.2.1,p.2.2} := by
    obtain ⟨a,b,c,_,_,_,e⟩:=Finset.card_eq_three.mp (tri F.val F.property)
    exact ⟨(a,b,c),e⟩
  choose triple ht using chooseFace
  let entry (F : {F // F∈T}) : Face:=((triple F).1.val,(triple F).2.1.val,(triple F).2.2.val)
  let fs:=T.attach.toList.map entry
  have isFace F : set (entry F)=(carry (number n)) F.val := by
    rw [ht F]; simp [DecoderBits.set,labels,entry,carry,number]
  refine ⟨fs,?_,?_,?_,?_⟩
  · ext f
    simp only [faceSet,fs,List.map_map,List.mem_toFinset,List.mem_map,Finset.mem_toList,Finset.mem_attach,
      true_and,Function.comp_apply,isFace,Finset.mem_map]
    exact ⟨fun ⟨F,e⟩=>⟨F.val,F.property,e⟩,fun ⟨F,h,e⟩=>⟨⟨F,h⟩,e⟩⟩
  · simp [fs]
  · have sub : T ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 :=
      fun F mem=>Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,tri F mem⟩
    simpa [fs,Finset.card_powersetCard] using Finset.card_le_card sub
  · intro f mem x hx
    obtain ⟨F,_,rfl⟩:=List.mem_map.mp mem
    simp only [entry,labels,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact (triple F).1.isLt
    · exact (triple F).2.1.isLt
    · exact (triple F).2.2.isLt

theorem modal_encoding {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] (y : Fin n→GridCurves.Point)
    {T : Faces n} (modal : Modal ν y T) :
    ∃ fs : List Face,faceSet fs=T.map (carry (number n)) ∧ fs.length=T.card ∧ fs.length≤n.choose 3 ∧
      ∀ f∈fs,∀ x∈labels f,x<n := by
  classical
  obtain ⟨x,eq⟩:=realized (Measure.pi (fun _ : Fin n=>ν)) (observed y) modal
  apply encoding T
  intro F h
  rw [←eq] at h
  unfold observed LocalFaces.labelledTriangles at h
  exact (Finset.mem_filter.mp h).2.1

end MostLikelyDelaunay.DecoderEncoding
