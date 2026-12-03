-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullJitterBall
import MostLikelyDelaunay.NormalCDF

namespace MostLikelyDelaunay.HullJitterTail
open HullAntiConcentration MeasureTheory ProbabilityTheory IncirclePolynomial Set
local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

def cube (q : ℕ) : Set Point := Ioc (-(q+2:ℝ)) (q+2) ×ˢ Ioc (-(q+2:ℝ)) (q+2)

theorem tail (q : ℕ) (pos : 0<q) :
    standardPair.real (cube q)ᶜ ≤ 1/((2:ℝ)^q) := by
  let μ:=gaussianReal 0 1
  let e:ℝ:=1/(8*(2:ℝ)^q)
  let K:ℝ:=q+2
  let J:=Ioc (-K) K
  obtain ⟨left,right⟩:=NormalCDF.bracket q pos
  change NormalCDF.phi (-K)≤e at left
  change 1-e≤NormalCDF.phi K at right
  have diff:=measureReal_sdiff (μ:=μ) (Iic_subset_Iic.mpr (by dsimp [K];linarith [Nat.cast_nonneg (α:=ℝ) q] : -K≤K)) measurableSet_Iic
  rw [show Iic K \ Iic (-K)=J by ext v;simp [J,and_comm]] at diff
  change μ.real J=NormalCDF.phi K-NormalCDF.phi (-K) at diff
  have sq : 1-4*e≤μ.real J*μ.real J :=by nlinarith only [left,right,diff,sq_nonneg (μ.real J-1)]
  change standardPair.real (J ×ˢ J)ᶜ≤_
  rw [measureReal_compl (measurableSet_Ioc.prod measurableSet_Ioc),probReal_univ]
  change 1-(μ.prod μ).real (J ×ˢ J) ≤ _
  rw [measureReal_prod_prod]
  calc _ ≤ 4*e := by linarith
       _ ≤ _ :=by dsimp [e];field_simp;norm_num

theorem many {I : Type*} [Fintype I] (q : ℕ) (pos : 0<q) :
    (Measure.pi (fun _ : I=>standardPair)).real {z | ∃ i,z i ∉ cube q} ≤ (Fintype.card I:ℝ)/2^q :=by
  let good:=cube q
  have mgood : MeasurableSet good := measurableSet_Ioc.prod measurableSet_Ioc
  rw [show {z : I→Point | ∃ i,z i ∉ cube q} = ⋃ i,(fun z:I→Point=>z i) ⁻¹' goodᶜ by ext z;simp [good]]
  calc _ ≤ _ := measureReal_iUnion_fintype_le _
       _ ≤ ∑ _ : I, (1/(2:ℝ)^q) :=by
         apply Finset.sum_le_sum
         intro i _
         rw [(measurePreserving_eval (fun _:I=>standardPair) i).measureReal_preimage mgood.compl.nullMeasurableSet]
         exact tail q pos
       _ = _ :=by simp;ring

theorem dyadic {s₀ b R : ℝ} (s t j : ℕ)
    (hs : 1/(2:ℝ)^s≤s₀) (hb : 1/(2:ℝ)^t≤b) (hj : R≤(2:ℝ)^j) (hr : 0≤R) :
    let k:=5+2*s+2*t+2*j
    0<(1/(2:ℚ)^k) ∧ (1/(2:ℚ)^k)≤1 ∧
      32*((1/(2:ℚ)^k : ℚ):ℝ)*R^2≤s₀^2*b^2 :=by
  intro k
  refine ⟨by positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)),?_⟩
  push_cast
  calc 32*(1/(2:ℝ)^k)*R^2 ≤ 32*(1/(2:ℝ)^k)*((2:ℝ)^j)^2 :=by gcongr
       _ = (1/(2:ℝ)^s)^2*(1/(2:ℝ)^t)^2 :=by rw [show k=5+(s+s)+(t+t)+(j+j) by dsimp [k];omega];simp only [pow_add];field_simp;ring
       _ ≤ s₀^2*b^2 :=by gcongr

end MostLikelyDelaunay.HullJitterTail
