-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullJitterTriples

set_option maxHeartbeats 800000

namespace MostLikelyDelaunay.HullJitterUnion
open IncirclePolynomial HullAntiConcentration HullJitterBall HullJitterTriples
open MeasureTheory Set

variable {I : Type*} [Fintype I]

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)))

def bad (c : I→Point) (s : I→ℝ) (d : ℝ) : Set (I→Point) :=
  {z | ∃ i j k,i≠j ∧ i≠k ∧ j≠k ∧
    |orient (location (c i) (s i) (z i)) (location (c j) (s j) (z j))
      (location (c k) (s k) (z k))|≤d}

private theorem swap (a b c : Point) : |orient b a c|=|orient a b c| :=by
  rw [show orient b a c= - orient a b c by unfold orient;ring,abs_neg]

private theorem cycle (a b c : Point) : |orient b c a|=|orient a b c| :=by
  congr 1;unfold orient;ring

theorem all_triples (c : I→Point) (s : I→ℝ) {s₀ b : ℝ} (hs : 0<s₀) (hb : 0<b)
    (scale : ∀ i,s i=0 ∨ s₀≤s i)
    (pairs : ∀ i j,i≠j → s i=0 → s j=0 → (s₀*b)^2≤sqDist (c i) (c j))
    (anchors : ∀ i j k,i≠j → i≠k → j≠k → s i=0 → s j=0 → s k=0 → s₀^2*b^2 < |orient (c i) (c j) (c k)|) :
    (Measure.pi (fun _ : I=>standardPair)).real (bad c s (s₀^2*b^2)) ≤
      (Fintype.card I:ℝ)^3*(b^2+b) :=by
  classical
  let P:=Measure.pi (fun _ : I=>standardPair)
  let eligible (e : Fin 3→I) := Function.Injective e ∧ s₀≤s (e 2) ∧
    (s₀≤s (e 1) ∨ (s (e 0)=0 ∧ s (e 1)=0 ∧ (s₀*b)^2≤sqDist (c (e 0)) (c (e 1))))
  let events (e : Fin 3→I) : Set (I→Point) :=if eligible e then
    {z | |orient (location (c (e 0)) (s (e 0)) (z (e 0))) (location (c (e 1)) (s (e 1)) (z (e 1)))
      (location (c (e 2)) (s (e 2)) (z (e 2)))|≤s₀^2*b^2} else ∅
  have mass (e : Fin 3→I) : P.real (events e)≤b^2+b :=by
    by_cases h:eligible e
    · simpa only [events,h,ite_true] using array e h.1 c s hs hb h.2.1 h.2.2
    · simp only [events,h,ite_false,measureReal_empty];positivity
  have sub : bad c s (s₀^2*b^2) ⊆ ⋃ e,events e :=by
    rintro z ⟨i,j,k,ij,ik,jk,thin⟩
    let site (i:I):=location (c i) (s i) (z i)
    change |orient (site i) (site j) (site k)|≤s₀^2*b^2 at thin
    have hit (i j k : I) (ij:i≠j) (ik:i≠k) (jk:j≠k) (last:s₀≤s k)
        (pair:s₀≤s j ∨ (s i=0 ∧ s j=0)) (small:|orient (site i) (site j) (site k)|≤s₀^2*b^2) :
        z∈⋃e,events e :=by
      let e : Fin 3→I:=![i,j,k]
      have g : eligible e := by
        refine ⟨?_,last,pair.imp id (fun h=>⟨h.1,h.2,pairs i j ij h.1 h.2⟩)⟩
        intro u v eq
        fin_cases u <;> fin_cases v <;> simp_all [e]
      exact Set.mem_iUnion.mpr ⟨e,by simp only [events,g,ite_true,mem_ofPred_eq];simpa [e,site] using small⟩
    rcases scale i with fi|si <;> rcases scale j with fj|sj <;> rcases scale k with fk|sk
    · exfalso
      apply (anchors _ _ _ ij ik jk fi fj fk).not_ge
      simpa [site,location,fi,fj,fk] using thin
    · exact hit i j k ij ik jk sk (Or.inr ⟨fi,fj⟩) thin
    · exact hit k i j ik.symm jk.symm ij sj (Or.inr ⟨fk,fi⟩) (by rwa [←cycle (site k) (site i) (site j)])
    · exact hit i j k ij ik jk sk (Or.inl sj) thin
    · exact hit j k i jk ij.symm ik.symm si (Or.inr ⟨fj,fk⟩) (by rwa [cycle (site i) (site j) (site k)])
    · exact hit j k i jk ij.symm ik.symm si (Or.inl sk) (by rwa [cycle (site i) (site j) (site k)])
    · exact hit k i j ik.symm jk.symm ij sj (Or.inl si) (by rwa [←cycle (site k) (site i) (site j)])
    · exact hit i j k ij ik jk sk (Or.inl sj) thin
  calc P.real (bad c s (s₀^2*b^2)) ≤ P.real (⋃e,events e) :=measureReal_mono sub
       _ ≤ ∑e,P.real (events e) :=measureReal_iUnion_fintype_le _
       _ ≤ ∑_ : Fin 3→I,(b^2+b) :=Finset.sum_le_sum (fun i _ => mass i)
       _ = _ :=by simp;ring

end MostLikelyDelaunay.HullJitterUnion
