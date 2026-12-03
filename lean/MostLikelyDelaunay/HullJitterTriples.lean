-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullJitterBall

set_option maxHeartbeats 800000

namespace MostLikelyDelaunay.HullJitterTriples
open IncirclePolynomial HullAntiConcentration HullJitterBall MeasureTheory ProbabilityTheory Set
open scoped ENNReal

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

private theorem fibre {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {S : Set (X×Y)} {b : ℝ} (hb : 0≤b) (hm : MeasurableSet S)
    (hs : ∀ x,Q.real (Prod.mk x ⁻¹' S) ≤ b) : (P.prod Q).real S ≤ b := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mp
  rw [Measure.prod_apply hm]
  exact (lintegral_mono (fun x => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mpr (hs x))).trans_eq (by simp)

def location (c : Point) (s : ℝ) (z : Point) : Point := c+s • z

def thin (a b c : Point) (r s t d : ℝ) : Set (Point×Point×Point) :=
  {z | |orient (location a r z.1) (location b s z.2.1) (location c t z.2.2)|≤d}

private theorem measurable_thin (a b c : Point) (r s t d : ℝ) : MeasurableSet (thin a b c r s t d) := by
  apply measurableSet_le _ measurable_const
  unfold orient location
  fun_prop

theorem mixed (a b c : Point) {r s t s₀ u : ℝ} (h₀ : 0<s₀) (ht : s₀≤t) (hu : 0<u)
    (hp : s₀≤s ∨ (r=0 ∧ s=0 ∧ (s₀*u)^2≤sqDist a b)) :
    (standardPair.prod (standardPair.prod standardPair)).real (thin a b c r s t (s₀^2*u^2)) ≤ u^2+u := by
  let P:=standardPair
  have bound : 0≤u^2+u :=by positivity
  apply fibre _ _ bound (measurable_thin ..)
  intro x
  let A:=location a r x
  let bad:Set Point:={y | sqDist A (location b s y)<(s₀*u)^2}
  let E := Prod.mk x ⁻¹' thin a b c r s t (s₀^2*u^2)
  have mE : MeasurableSet E := (measurable_thin ..).preimage (measurable_const.prodMk measurable_id)
  have mB : MeasurableSet bad := by
    apply measurableSet_lt _ measurable_const
    unfold sqDist location
    fun_prop
  have small : P.real bad ≤ u^2 := by
    rcases hp with hs | ⟨hr,hs,sep⟩
    · exact (measureReal_mono (μ:=P) (show bad ⊆ {z : Point | sqDist A (b+s • z)≤(s₀*u)^2} from fun z h=>(show sqDist A (b+s • z) < (s₀*u)^2 from h).le)).trans (small_ball A b h₀ hs hu.le)
    · have empty : bad=∅ := by
        ext y;change (sqDist (location a r x) (location b s y)<(s₀*u)^2) ↔ False
        simp only [hr,hs,location,zero_smul,add_zero]
        exact iff_false_intro (not_lt_of_ge sep)
      simpa [empty] using sq_nonneg u
  let G := E ∩ (badᶜ ×ˢ univ)
  have mG : MeasurableSet G:=mE.inter (mB.compl.prod MeasurableSet.univ)
  have good : (P.prod P).real G≤u :=by
    apply fibre _ _ hu.le mG
    intro y
    by_cases near:y∈bad
    · have empty : Prod.mk y ⁻¹' G=∅ :=by ext z; simp [G,near]
      rw [empty];simpa using hu.le
    · apply (measureReal_mono (μ:=P) (show Prod.mk y ⁻¹' G⊆{z | |orient A (location b s y) (c+t • z)|≤s₀^2*u^2} from fun _ h=>h.1)).trans
      exact orient_given A _ _ h₀ ht hu (le_of_not_gt near)
  have sub : E ⊆ (bad ×ˢ univ) ∪ G :=by
    intro z h
    by_cases near:z.1∈bad
    · exact Or.inl ⟨near,trivial⟩
    · exact Or.inr ⟨h,near,trivial⟩
  calc (P.prod P).real E ≤ _ := measureReal_mono sub
       _ ≤ (P.prod P).real (bad ×ˢ univ)+(P.prod P).real G := measureReal_union_le _ _
       _ ≤ _ :=by rw [measureReal_prod_prod,probReal_univ,mul_one];exact add_le_add small good

theorem array {I : Type*} [Fintype I] (e : Fin 3→I) (he : Function.Injective e) (c : I→Point)
    (s : I→ℝ) {u s₀ : ℝ} (h₀ : 0<s₀) (hu : 0<u) (last : s₀≤s (e 2))
    (pair : s₀≤s (e 1) ∨ (s (e 0)=0 ∧ s (e 1)=0 ∧ (s₀*u)^2≤sqDist (c (e 0)) (c (e 1)))) :
    (Measure.pi (fun _ : I=>standardPair)).real {z | |orient (location (c (e 0)) (s (e 0)) (z (e 0)))
      (location (c (e 1)) (s (e 1)) (z (e 1))) (location (c (e 2)) (s (e 2)) (z (e 2)))|≤s₀^2*u^2} ≤ u^2+u := by
  let P:=standardPair
  have f:=((MeasurePreserving.id P).prod (measurePreserving_piFinTwo (fun _ : Fin 2=>P))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3=>P) 0)
  have h:=f.comp (SharedCoordinates.reindex_iid P e he)
  apply (h.measureReal_preimage (measurable_thin (c (e 0)) (c (e 1)) (c (e 2))
    (s (e 0)) (s (e 1)) (s (e 2)) (s₀^2*u^2)).nullMeasurableSet).le.trans
  exact mixed _ _ _ h₀ last hu pair

end MostLikelyDelaunay.HullJitterTriples
