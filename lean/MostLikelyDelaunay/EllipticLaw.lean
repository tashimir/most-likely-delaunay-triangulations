-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticBlocks
import MostLikelyDelaunay.SingleSchedule
import MostLikelyDelaunay.Diffuse

namespace MostLikelyDelaunay.EllipticLaw
open MeasureTheory SingleSchedule CandidateTemplate Enumerated SingleConstruction
open GridEdgeListProducer GridSparseLabels EllipticBlocks EllipticRanges

def RotationInvariant (ν : Measure ℂ) := ∀ u : ℂ, ‖u‖=1 → MeasurePreserving (fun z : ℂ=>u*z) ν ν

noncomputable def projection (ν : Measure ℂ) := ν.map (fun z : ℂ=>inner ℝ (1:ℂ) z)

theorem common (ν : Measure ℂ) (h : RotationInvariant ν) (u : ℂ) (unit : ‖u‖=1) :
    ν.map (fun z : ℂ=>inner ℝ u z)=projection ν := by
  let R := fun z : ℂ=>u*z
  have eqn := (h u unit).map_eq
  have piMeas : Measurable (fun z : ℂ=>inner ℝ u z) := (continuous_const.inner continuous_id).measurable
  have same : (fun z : ℂ=>inner ℝ u z) ∘ R = fun z : ℂ=>inner ℝ (1:ℂ) z := by
    funext z
    change ((u*z)*star u).re=(z*star (1:ℂ)).re
    rw [mul_comm u z,mul_assoc,Complex.star_def,Complex.mul_conj,←Complex.sq_norm,unit]
    simp
  calc _ = (ν.map R).map (fun z : ℂ=>inner ℝ u z) := congrArg (fun η : Measure ℂ=>η.map (fun z : ℂ=>inner ℝ u z)) eqn.symm
       _ = projection ν := by rw [Measure.map_map piMeas (h u unit).measurable,same];rfl

structure Valid (F : Constants) (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : Prop where
  exponent_pos : 0<F.exponent
  c_pos : 0<F.c
  density_pos : 0<F.density
  scalar_bound : ∃ G : ℝ, 0≤G ∧ μ≤ENNReal.ofReal G • volume ∧ G*‖M.symm.toContinuousLinearMap‖≤F.density
  strips : Strip.BoundedStrips (ν.map M) F.density
  tail_pos : 0<F.tailPower
  tailBound : ∀ j : ℕ,1≤j → (ν.map M).real {x | (2:ℝ)^j<‖x‖}≤F.tailC/(j:ℝ)^(F.tailPower:ℝ)
  block : ∀ raw : List Arc,∀ A : Template raw, Degree raw → Simple raw → Fin (names raw).length →
    0<beta F raw ∧ beta F raw≤1/2 ∧ ∃ b : Block (bound F raw),BlockCert M A μ b (beta F raw)

theorem from_law (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (rot : RotationInvariant ν)
    {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ} (cap : ∀ x,f x≤G)
    (pdf : projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (F : Constants) (p : IsProbabilityMeasure (projection ν)), @Valid F M ν (projection ν) p := by
  let μ:=projection ν
  have p : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (continuous_const.inner continuous_id).measurable.aemeasurable).mpr inferInstance
  let := p
  obtain ⟨C,_,γ,hγ,env⟩:=tail
  have half : MeasurePreserving (fun z : ℂ=>-z) ν ν := by simpa using rot (-1) (by simp)
  have sym := ProjectionTail.symmetric_projection ν half (1:ℂ)
  have transferred:=ProjectionTail.projection_condition ν (1:ℂ) (by simp) env
  let lo := ‖M.symm.toContinuousLinearMap‖⁻¹
  let hi := ‖M.toContinuousLinearMap‖
  have score:=EllipticProjection.scale_bounds M (n:=(1:ℂ)) (by simp)
  have lh : lo≤hi := score.2.1.trans score.2.2
  have lp : 0<lo := by
    by_contra! z
    have zero : ‖M.symm.toContinuousLinearMap‖=0 := by
      rcases eq_or_lt_of_le (norm_nonneg M.symm.toContinuousLinearMap) with e|a
      · exact e.symm
      · exact False.elim ((not_lt_of_ge z) (inv_pos.mpr a))
    have eqn := DFunLike.congr_fun (norm_eq_zero.mp zero) (M 1)
    change M.symm (M 1)=0 at eqn
    simp at eqn
  have hf := EllipticCertificates.of_tail lo hi lp lh μ mf nonneg cap pdf sym
    (by have := one_le M; linarith : 2≤6*condition M) (by positivity : 0≤(C:ℝ))
    (by exact_mod_cast hγ : 0<(γ:ℝ)) transferred
  obtain ⟨e,c,d,k,a,he,hc,_,good⟩:=constants M μ hf
  obtain ⟨C',_,tail'⟩:=EllipticTail.same_exponent ν M.toContinuousLinearMap hγ env
  have hpG : 0≤G := (nonneg 0).trans (cap 0)
  have strips:=Elliptic.strip_bound ν μ M (common ν rot) hpG (DensityNormalization.domination μ f pdf cap)
  let den:=⌈G*‖M.symm.toContinuousLinearMap‖⌉₊+1
  let F : Constants:=⟨e,c,d,k,a,den,C',γ⟩
  have Gbound : G*‖M.symm.toContinuousLinearMap‖≤(den:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  refine ⟨F,p,he,hc,Nat.succ_pos _,⟨G,hpG,DensityNormalization.domination μ f pdf cap,Gbound⟩,?_,hγ,tail',?_⟩
  · intro u hu a b ab
    apply (strips u hu a b ab).trans
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ab)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  · intro raw A degree simple v
    rw [bound_eq F he hc raw]
    exact good raw A degree simple v

end MostLikelyDelaunay.EllipticLaw
