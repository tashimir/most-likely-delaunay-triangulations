-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullEvents
import Mathlib.Analysis.Convex.Join
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MostLikelyDelaunay.HullTriangleMap
open Set MeasureTheory IncirclePolynomial

def square : Set Point := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
def domain : Set Point := square ∩ {x | x.1≠1 ∨ x.2=0}

noncomputable def atPoint (a b c : Point) (x : Point) : Point :=
  a+x.1 • (c-a)+((1-x.1)*x.2) • (b-a)

private theorem interpolation (a b c : Point) (t y : ℝ) :
    (1-t) • ((1-y) • a+y • b)+t • c=atPoint a b c (t,y) := by
  apply Prod.ext <;> simp [atPoint,smul_eq_mul] <;> ring

theorem image (a b c : Point) : atPoint a b c '' domain=convexHull ℝ ({a,b,c}:Set Point) := by
  rw [←convexJoin_segment_singleton (𝕜:=ℝ) a b c]
  ext z
  constructor
  · rintro ⟨⟨t,y⟩,⟨⟨ht,hy⟩,_⟩,rfl⟩
    rw [mem_convexJoin]
    refine ⟨(1-y) • a+y • b,?_,c,by simp,?_⟩
    · rw [segment_eq_image]
      exact ⟨y,hy,rfl⟩
    · rw [segment_eq_image]
      exact ⟨t,ht,interpolation a b c t y⟩
  · rw [mem_convexJoin]
    rintro ⟨v,hv,c',hc,hz⟩
    have ce : c'=c := hc
    subst c'
    rw [segment_eq_image] at hv hz
    obtain ⟨y,hy,rfl⟩:=hv
    obtain ⟨t,ht,rfl⟩:=hz
    by_cases h:t=1
    · subst t
      refine ⟨(1,0),⟨⟨⟨by norm_num,le_rfl⟩,⟨le_rfl,by norm_num⟩⟩,Or.inr rfl⟩,?_⟩
      simp [atPoint]
    · exact ⟨(t,y),⟨⟨ht,hy⟩,Or.inl h⟩,(interpolation a b c t y).symm⟩

theorem injective {a b c : Point} (nonzero : orient a b c ≠ 0) :
    InjOn (atPoint a b c) domain := by
  rintro ⟨t,y⟩ hx ⟨u,z⟩ hw points
  have X := congrArg Prod.fst points
  have Y := congrArg Prod.snd points
  simp only [atPoint,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul] at X Y
  have T : (t-u)*orient a b c=0 := by
    unfold orient
    linear_combination -(b.2-a.2)*X+(b.1-a.1)*Y
  obtain rfl := sub_eq_zero.mp ((mul_eq_zero.mp T).resolve_right nonzero)
  by_cases h:t=1
  · have e : t≠1 ∨ y=0 := hx.2
    have f : t≠1 ∨ z=0 := hw.2
    rw [e.resolve_left (not_not.mpr h),f.resolve_left (not_not.mpr h)]
  · have W : ((1-t)*(y-z))*orient a b c=0 := by
      unfold orient
      linear_combination (c.2-a.2)*X-(c.1-a.1)*Y
    have P := (mul_eq_zero.mp W).resolve_right nonzero
    have equ : y=z := sub_eq_zero.mp ((mul_eq_zero.mp P).resolve_left (sub_ne_zero.mpr (Ne.symm h)))
    rw [equ]

theorem measurable : MeasurableSet domain :=
  (measurableSet_Icc.prod measurableSet_Icc).inter
    (((measurable_fst (measurableSet_singleton (1:ℝ))).compl).union
      (measurable_snd (measurableSet_singleton (0:ℝ))))

theorem full : domain =ᵐ[(volume : Measure Point)] square := by
  have avoid : ∀ᵐ x ∂(volume : Measure Point), x.1≠1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ))).ae (volume.ae_ne 1)
  filter_upwards [avoid] with x hx
  apply propext
  change (x∈square ∧ (x.1≠1 ∨ x.2=0)) ↔ x∈square
  exact ⟨And.left,fun h=>⟨h,Or.inl hx⟩⟩

end MostLikelyDelaunay.HullTriangleMap
