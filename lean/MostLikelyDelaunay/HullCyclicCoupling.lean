-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullCyclicEvents
import MostLikelyDelaunay.HullJitterCoupling

namespace MostLikelyDelaunay.HullCyclicCoupling
open MeasureTheory ProbabilityTheory Set IncirclePolynomial HullLabelDecoder HullCyclic
open HullAntiConcentration HullJitterBall HullJitterTriples
open HullJitterGuard HullJitterCoupling

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

theorem boundary_probability {A I : Type*} [Fintype A] [Fintype I]
    (c : A ⊕ I → Point) (s : A ⊕ I → ℝ) {U s₀ b τ : ℝ}
    (q : ℕ) (qn : 0<q) (U₀ : 0≤U)
    (centres : ∀i,boxed (c i) U) (s₀p : 0<s₀) (bp : 0<b) (τp : 0<τ) (τ₁ : τ≤1)
    (precision : 32*τ*(U+((q:ℝ)+2))^2 ≤ s₀^2*b^2)
    (scale : ∀i,s i=0 ∨ s₀≤s i) (scale_max : ∀i,s i≤1)
    (pairs : ∀ i j,i≠j → s i=0 → s j=0 → (s₀*b)^2≤sqDist (c i) (c j))
    (anchors : ∀ i j k,i≠j → i≠k → j≠k → s i=0 → s j=0 → s k=0 → s₀^2*b^2 < |orient (c i) (c j) (c k)|)
    (h : Boundary A I) :
    let P:=Measure.pi (fun _ : A ⊕ I => standardPair)
    let oldEvent := {z | realizes (site c s z) h}
    let newEvent := {z | realizes (site c (fun i => positiveScale (s i) τ) z) h}
    |P.real oldEvent - P.real newEvent| ≤
      (Fintype.card (A ⊕ I):ℝ)^3*(b^2+b)+(Fintype.card (A ⊕ I):ℝ)/2^q := by
  intro P oldEvent newEvent
  let disagreement := (oldEvent \ newEvent) ∪ (newEvent \ oldEvent)
  let J : ℝ := U+(q+2:ℝ)
  have jp : 0<J :=by dsimp [J];positivity
  have sub : disagreement ⊆ HullJitterUnion.bad c s (s₀^2*b^2) ∪ {z | ∃ i,z i ∉ HullJitterTail.cube q} :=by
    intro z diff
    by_contra ex
    have margins : z∉HullJitterUnion.bad c s (s₀^2*b^2) := fun h=>ex (Or.inl h)
    have box : z∉{z : (A ⊕ I)→Point | ∃ i,z i∉HullJitterTail.cube q} := fun h=>ex (Or.inr h)
    have draw (i:A ⊕ I) : boxed (z i) (q+2:ℝ) :=by
      have inside : z i ∈ HullJitterTail.cube q := by by_contra h;exact box ⟨i,h⟩
      exact ⟨abs_le.mpr ⟨inside.1.1.le,inside.1.2⟩,abs_le.mpr ⟨inside.2.1.le,inside.2.2⟩⟩
    let p := site c s z
    let d (i:A ⊕ I) : Point := if s i=0 then τ • z i else 0
    have actual (i:A ⊕ I) : p i+d i = site c (fun j=>positiveScale (s j) τ) z i :=by
      by_cases h : s i=0 <;> simp [p,site,d,h,location,positiveScale]
    have base (i:A ⊕ I) : boxed (p i) J := by
      have ss : 0≤s i := (scale i).elim (fun e=>e.ge) (fun e=>s₀p.le.trans e)
      exact shifted (centres i) (draw i) ss (scale_max i)
    have move (i:A ⊕ I) : boxed (d i) (τ*J) :=by
      by_cases h:s i=0
      · rw [show d i=τ • z i by simp [d,h]]
        apply scaled _ τp.le
        exact ⟨(draw i).1.trans (by dsimp [J];linarith),(draw i).2.trans (by dsimp [J];linarith)⟩
      · rw [show d i=0 by simp [d,h]]
        simp only [boxed,Prod.fst_zero,Prod.snd_zero,abs_zero,and_self]
        exact mul_nonneg τp.le jp.le
    have gap (a b' k : A ⊕ I) (ab:a≠b') (ak:a≠k) (bk:b'≠k) : s₀^2*b^2 < |orient (p a) (p b') (p k)| :=by
      by_contra! h
      exact margins ⟨a,b',k,ab,ak,bk,h⟩
    have stab := HullCyclic.preserve p d τp.le τ₁ (show 0<s₀^2*b^2 by positivity) precision base move gap h
    have iffEvent : z ∈ oldEvent ↔ z ∈ newEvent := by
      simpa only [oldEvent,newEvent,Set.mem_ofPred_eq,p,actual] using stab
    rcases diff with ⟨old,notNew⟩ | ⟨new,notOld⟩
    · exact notNew (iffEvent.mp old)
    · exact notOld (iffEvent.mpr new)
  have symmbound : P.real (disagreement) ≤ _ := measureReal_mono sub
  calc |P.real oldEvent - P.real newEvent| ≤ P.real (disagreement) := by
         have l : oldEvent ⊆ newEvent ∪ (disagreement) := by
           intro x hx; by_cases h : x∈newEvent; exact Or.inl h; exact Or.inr (Or.inl ⟨hx,h⟩)
         have r : newEvent ⊆ oldEvent ∪ (disagreement) := by
           intro x hx; by_cases h : x∈oldEvent; exact Or.inl h; exact Or.inr (Or.inr ⟨hx,h⟩)
         have lbound := (measureReal_mono (μ:=P) l).trans (measureReal_union_le _ _)
         have rbound := (measureReal_mono (μ:=P) r).trans (measureReal_union_le _ _)
         exact abs_le.mpr ⟨by linarith,by linarith⟩
       _ ≤ _ := symmbound
       _ ≤ _ :=measureReal_union_le _ _
       _ ≤ _ :=add_le_add (HullJitterUnion.all_triples c s s₀p bp scale pairs anchors) (HullJitterTail.many q qn)

end MostLikelyDelaunay.HullCyclicCoupling
