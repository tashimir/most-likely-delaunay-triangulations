-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullGeometry
import MostLikelyDelaunay.NormalCDF

namespace MostLikelyDelaunay.HullProbe

open MeasureTheory ProbabilityTheory Set IncirclePolynomial HullGeometry

noncomputable def probeInCore (m : ℕ) : Set Point :=
  {z | (10*m+z.1,10*(m:ℝ)^2+z.2) ∈ core m}

theorem core_probability (m : ℕ) (hm : 0<m) :
    1-1/(2:ℝ)^(m+5) ≤ ((gaussianReal 0 1).prod (gaussianReal 0 1)).real (probeInCore m) := by
  let μ := gaussianReal 0 1
  let b := m+5
  let K : ℝ := (b:ℝ)+2
  let e : ℝ := 1/(8*(2:ℝ)^b)
  let J := Ioc (-K) K
  have bracket := NormalCDF.bracket b (by dsimp [b]; omega)
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have nt : -K ≤ K := by linarith
  have intv := measureReal_sdiff (μ:=μ) (Iic_subset_Iic.mpr nt) measurableSet_Iic
  have seteq : Iic K \ Iic (-K) = J := by ext x; simp [J,and_comm]
  rw [seteq] at intv
  have lower : 1-2*e ≤ μ.real J := by
    change NormalCDF.phi (-K) ≤ e ∧ 1-e ≤ NormalCDF.phi K at bracket
    change μ.real J=NormalCDF.phi K-NormalCDF.phi (-K) at intv
    linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have kx : K ≤ 10*m := by dsimp [K,b]; push_cast; linarith
  have ky : K ≤ 10*(m:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm') (show (0:ℝ)≤m by positivity)]
  have good : J ×ˢ J ⊆ probeInCore m := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    exact rectangle_mem hm (by linarith) (by linarith) (by linarith) (by linarith)
  have lower2 : 1-4*e ≤ μ.real J*μ.real J := by nlinarith only [lower,sq_nonneg (μ.real J-1)]
  have square := measureReal_mono (μ:=μ.prod μ) good
  rw [measureReal_prod_prod] at square
  apply le_trans _ (lower2.trans square)
  dsimp only [e,b]
  have den : 0<(2:ℝ)^(m+5) := by positivity
  field_simp
  linarith

end MostLikelyDelaunay.HullProbe
