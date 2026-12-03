-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.EllipticProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace MostLikelyDelaunay.Strip
open MeasureTheory Complex
open scoped InnerProductSpace

def BoundedStrips (ν : Measure ℂ) (G : ℝ) : Prop :=
  ∀ u : ℂ, ‖u‖=1 → ∀ a b : ℝ, a≤b →
    ν.real ((fun z => inner ℝ u z) ⁻¹' Set.Icc a b) ≤ G*(b-a)

noncomputable def direction (a : ℝ) : ℂ := ⟨Real.cos a,Real.sin a⟩

theorem direction_unit (a : ℝ) : ‖direction a‖=1 := by
  have h := Real.cos_sq_add_sin_sq a
  have sq := Complex.sq_norm (direction a)
  change ‖direction a‖^2=Real.cos a*Real.cos a+Real.sin a*Real.sin a at sq
  nlinarith only [h,sq,norm_nonneg (direction a)]

private theorem project (a : ℝ) (z : ℂ) :
    inner ℝ (direction a) z = Real.cos a*z.re+Real.sin a*z.im := by
  change z.re*Real.cos a-z.im*(-Real.sin a)=_
  ring

private theorem polar (o z : ℂ) (a : ℝ) :
    inner ℝ (direction a) z-inner ℝ (direction a) o =
      ‖z-o‖*Real.cos ((z-o).arg-a) := by
  rw [←inner_sub_right,project,Real.cos_sub]
  have hx := Complex.norm_mul_cos_arg (z-o)
  have hy := Complex.norm_mul_sin_arg (z-o)
  linear_combination -(Real.cos a)*hx - (Real.sin a)*hy

private theorem near (u : ℝ) (lo : -4≤u) (hi : u≤4) (N : ℕ) (pos : 0<N) :
    ∃ i : Fin (8*N+1), 0 ≤ u-((i:ℝ)/N-4) ∧ u-((i:ℝ)/N-4) ≤ 1/N := by
  let k := ⌊(u+4)*N⌋₊
  have hp : (0:ℝ)<N := by exact_mod_cast pos
  have h0 : 0≤(u+4)*N := mul_nonneg (by linarith) hp.le
  have lower := Nat.floor_le h0
  have upper := Nat.lt_floor_add_one ((u+4)*N)
  have cap : k ≤ 8*N := by
    exact_mod_cast (show (k:ℝ) ≤ 8*N by nlinarith only [lower,mul_nonneg (sub_nonneg.mpr hi) hp.le])
  refine ⟨⟨k,by omega⟩,?_,?_⟩
  · change 0≤u-((k:ℝ)/N-4)
    have h := (div_le_iff₀ hp).2 lower
    linarith
  · change u-((k:ℝ)/N-4)≤1/N
    have h : u+4≤(k+1:ℝ)/N := (le_div_iff₀ hp).2 upper.le
    rw [add_div] at h
    linarith

theorem circle_zero (ν : Measure ℂ) [IsProbabilityMeasure ν] {G : ℝ} (g : 0≤G)
    (strip : BoundedStrips ν G) (o : ℂ) (R : ℝ) :
    ν {z | ‖z-o‖=R}=0 := by
  by_cases hr : R<0
  · rw [show {z : ℂ | ‖z-o‖=R}=∅ from Set.eq_empty_iff_forall_notMem.mpr
        (fun z h => hr.not_ge (h ▸ norm_nonneg (z-o))),measure_empty]
  have r := le_of_not_gt hr
  let A := {z : ℂ | ‖z-o‖=R}
  suffices zero : ν.real A=0 by
    simpa only [measureReal_def,ENNReal.toReal_eq_zero_iff,measure_ne_top ν A,or_false] using zero
  apply le_antisymm _ measureReal_nonneg
  by_contra! bad
  obtain ⟨N,hN⟩ := exists_nat_gt (9*G*R / ν.real A + 1)
  have hp : (0:ℝ)<N := by
    have := div_nonneg (show 0≤9*G*R by positivity) bad.le
    linarith
  have one : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by exact_mod_cast hp)
  let angle (i : Fin (8*N+1)) := (i:ℝ)/N-4
  let top (i : Fin (8*N+1)) := inner ℝ (direction (angle i)) o+R
  let width := R/(N:ℝ)^2
  let S (i : Fin (8*N+1)) := (fun z => inner ℝ (direction (angle i)) z) ⁻¹' Set.Icc (top i-width) (top i)
  have cover : A ⊆ ⋃ i,S i := by
    intro z hz
    change ‖z-o‖=R at hz
    have π : Real.pi<4 := by
      by_contra! h
      have b := Real.monotoneOn_sin (a:=2/3) (b:=Real.pi/6)
        (by constructor <;> linarith) (by constructor <;> linarith) (by linarith)
      rw [Real.sin_pi_div_six] at b
      linarith [Real.sin_gt_sub_cube (by norm_num : (0:ℝ)<2/3)]
    obtain ⟨i,lo,hi⟩ := near (z-o).arg (by linarith [Complex.neg_pi_lt_arg (z-o)])
      (by linarith [Complex.arg_le_pi (z-o)]) N (by exact_mod_cast hp)
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    change top i-width ≤ inner ℝ (direction (angle i)) z ∧ _ ≤ top i
    have ident := polar o z (angle i)
    rw [hz] at ident
    let a := (z-o).arg-angle i
    have lo' : 0≤a := lo
    have hi' : a≤1/N := hi
    have sq : a^2≤(1/(N:ℝ))^2 := pow_le_pow_left₀ lo' hi' 2
    have loss := Real.one_sub_sq_div_two_le_cos (x:=a)
    have small : a^2/2 ≤ 1/(N:ℝ)^2 := by
      rw [div_pow,one_pow] at sq
      linarith [sq_nonneg a]
    have c : 1-1/(N:ℝ)^2≤Real.cos a := by linarith
    change _ = R*Real.cos a at ident
    dsimp only [top,width]
    constructor
    · have m := mul_le_mul_of_nonneg_left c r
      rw [mul_sub,mul_one,mul_one_div] at m
      linarith
    · linarith only [ident,mul_le_mul_of_nonneg_left (Real.cos_le_one a) r]
  have cap (i) : ν.real (S i) ≤ G*width := by
    have w : 0≤width := by dsimp [width]; positivity
    simpa only [sub_sub_cancel] using strip _ (direction_unit (angle i)) (top i-width) (top i) (by linarith)
  have mass := (measureReal_mono cover).trans ((measureReal_iUnion_fintype_le S).trans (Finset.sum_le_sum (fun i _=>cap i)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at mass
  push_cast at mass
  have coef : (8:ℝ)*N+1 ≤ 9*N := by linarith
  have slope : 0 ≤ G*width := by dsimp [width]; positivity
  have bound := mass.trans (mul_le_mul_of_nonneg_right coef slope)
  have simplify : 9*(N:ℝ)*(G*width)=9*G*R/N := by dsimp [width]; field_simp
  rw [simplify] at bound
  have small := (le_div_iff₀ hp).1 bound
  have large := (div_lt_iff₀ bad).1 (show 9*G*R/ν.real A < N by linarith)
  linarith

end MostLikelyDelaunay.Strip
