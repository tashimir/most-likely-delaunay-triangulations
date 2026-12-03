-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankTypes
import MostLikelyDelaunay.GenericInputMeasure
import MostLikelyDelaunay.CountingCandidates
import MostLikelyDelaunay.GridMass

namespace MostLikelyDelaunay.CountingGeneric
open MeasureTheory ProbabilityTheory RankLaw RankTypes StabilityFaces
open StabilityGeneric GenericInputMeasure TypeClassifier IncirclePolynomial

private noncomputable def coordinates (n : ℕ) : Arrays n ≃L[ℝ] (Fin n→ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z i => (⟨z.1 i,z.2 i⟩ : ℂ)
      invFun := fun w => (fun i=>(w i).re,fun i=>(w i).im)
      map_add' := fun _ _ => rfl
      map_smul' := by intro r z; funext i; apply Complex.ext <;> simp [Complex.real_smul]
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem actual (n : ℕ) : ∀ᵐ z ∂(law n).prod (law n),∃ F,classify (plane z)=some F := by
  classical
  let E:=coordinates n
  have ac : law n ≪ (volume : Measure (Fin n→ℝ)) := product_ac _ _
    (fun _=>gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero)
  let : (volume : Measure (Arrays n)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin n→ℝ)) (volume : Measure (Fin n→ℝ))
  let : SigmaFinite ((volume : Measure (Arrays n)).map E) := E.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  let : Measure.IsAddHaarMeasure ((volume : Measure (Arrays n)).map E) := E.isAddHaarMeasure_map volume
  have change : Measure.QuasiMeasurePreserving E volume volume :=
    ⟨E.continuous.measurable,Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
  have ae := (ac.prod ac).ae_le (change.ae (generic_volume (fun _=>(0,0))))
  filter_upwards [ae] with z hz
  have eqn : (fun i=>point (0,0) 1 (E z i)) = plane z := by
    funext i
    change (0+1*z.1 i,0+1*z.2 i)=_
    simp [plane]
  rw [eqn] at hz
  exact ⟨_,(geometric _).trans (ite_eq_left hz)⟩

theorem inside (n : ℕ) :
    ∀ᵐ z ∂(law n).prod (law n),z∈GridMass.window n →
      z∈⋃ F∈CountingCandidates.candidates n,event F := by
  have hx : ∀ᵐ z∂(law n).prod (law n),Function.Injective z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (injective_ae n)
  filter_upwards [actual n,hx] with z h hinj
  obtain ⟨F,hF⟩:=h
  intro hbox
  let k : ℝ := CountingGrid.side n
  have pos : 0<k := by change 0<((n.sqrt+1:ℕ):ℝ);positivity
  let p (i : Fin n) : Point := (k*z.1 i,k*z.2 i)
  have frame := GaussianFourEvent.classifier_frame (plane z) pos.ne' (0,0)
  have simplify : classify p=classify (plane z) := by
    apply Eq.trans _ frame
    congr 1
    funext i
    change (k*z.1 i,k*z.2 i)=(k*z.1 i+0,k*z.2 i+0)
    simp
  have hxi : Function.Injective (fun i => (p i).1) := by
    intro i j eqn
    exact hinj (mul_left_cancel₀ pos.ne' eqn)
  have member := CountingCandidates.membership (p:=p) hbox (simplify.trans hF) hxi
  exact Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr ⟨member,hF⟩⟩

end MostLikelyDelaunay.CountingGeneric
