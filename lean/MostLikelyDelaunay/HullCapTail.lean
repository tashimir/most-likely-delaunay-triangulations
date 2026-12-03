-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullAntiConcentration
import MostLikelyDelaunay.NormalCDF

namespace MostLikelyDelaunay.HullCapTail

open ProbabilityTheory MeasureTheory Set IncirclePolynomial HullAntiConcentration

def radius (q : ℕ) := 10*(q+10)

noncomputable def discarded (q : ℕ) (d : ℝ) : Set Point :=
  {z | 0<z.1+d ∧ ((radius q:ℝ)<z.1+d ∨ (radius q:ℝ)< |z.2|)}

theorem discarded_probability (q : ℕ) {d : ℝ} (hd : |d|≤1) :
    3*standardPair.real (discarded q d) ≤ 1/(2:ℝ)^q := by
  let μ := gaussianReal 0 1
  let b := q+2
  let K : ℝ := (b:ℝ)+2
  let e : ℝ := 1/(8*(2:ℝ)^b)
  let J := Ioc (-K) K
  have tails:=NormalCDF.bracket b (by dsimp [b]; omega)
  have hk : 0≤K := by dsimp [K]; positivity
  have intv:=measureReal_sdiff (μ:=μ) (Iic_subset_Iic.mpr (by linarith : -K≤K)) measurableSet_Iic
  have diff : Iic K \ Iic (-K)=J := by ext x; simp [J,and_comm]
  rw [diff] at intv
  change NormalCDF.phi (-K) ≤ e ∧ 1-e≤NormalCDF.phi K at tails
  change μ.real J=NormalCDF.phi K-NormalCDF.phi (-K) at intv
  have sq : 1-4*e≤μ.real J*μ.real J := by nlinarith only [intv,tails.1,tails.2,sq_nonneg (μ.real J-1)]
  have big : K+1≤radius q := by dsimp [K,b,radius]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) q]
  have sub : discarded q d ⊆ (J ×ˢ J)ᶜ := by
    rintro ⟨x,y⟩ ⟨_,out⟩ ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    rcases out with h | h
    · change (radius q:ℝ)<x+d at h
      linarith [(abs_le.mp hd).2]
    · change (radius q:ℝ)< |y| at h
      exact h.not_ge ((abs_le.mpr ⟨hy.le,hy'⟩).trans (by linarith))
  let : IsProbabilityMeasure standardPair := inferInstanceAs (IsProbabilityMeasure (μ.prod μ))
  have poor := measureReal_mono (μ:=standardPair) sub
  rw [measureReal_compl (measurableSet_Ioc.prod measurableSet_Ioc)] at poor
  simp only [probReal_univ] at poor
  change standardPair.real (discarded q d) ≤ 1-(μ.prod μ).real (J ×ˢ J) at poor
  rw [measureReal_prod_prod] at poor
  have rem : 12*e≤1/(2:ℝ)^q := by
    dsimp [e,b]; rw [pow_add]; norm_num; field_simp; norm_num
  linarith

theorem discarded_cap_integral (q : ℕ) {d p : ℝ} (hd : |d|≤1) (hp : 1/3≤p)
    (mass : Point→ℝ) (hi : IntegrableOn mass (discarded q d) standardPair)
    (hb : ∀ x∈discarded q d, mass x≤1) :
    (∫ x in discarded q d,mass x ∂standardPair)/p ≤ 1/(2:ℝ)^q := by
  let : IsProbabilityMeasure standardPair := inferInstanceAs
    (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  have hm : MeasurableSet (discarded q d) := by
    apply MeasurableSet.inter
    · exact (measurable_fst.add_const d) measurableSet_Ioi
    · exact ((measurable_fst.add_const d) measurableSet_Ioi).union ((show Measurable (fun z:Point=> |z.2|) by fun_prop) measurableSet_Ioi)
  have leq := setIntegral_mono_on hi (integrableOn_const (C:=(1:ℝ))) hm hb
  rw [setIntegral_const,smul_eq_mul,mul_one] at leq
  apply (div_le_iff₀ (by linarith : 0<p)).2
  have h1 := mul_le_mul_of_nonneg_left hp (show 0≤1/(2:ℝ)^q by positivity)
  linarith [discarded_probability q hd]

end MostLikelyDelaunay.HullCapTail
