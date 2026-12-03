-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullJitterGuard
import MostLikelyDelaunay.HullJitterTail
import MostLikelyDelaunay.HullJitterUnion
import MostLikelyDelaunay.HullEvents

namespace MostLikelyDelaunay.HullJitterCoupling
open MeasureTheory ProbabilityTheory Set IncirclePolynomial HullAntiConcentration
open HullJitterBall HullJitterTriples HullJitterGuard

noncomputable def positiveScale (s τ : ℝ) := if s=0 then τ else s

def site {I : Type*} (c : I→Point) (s : I→ℝ) (z : I→Point) (i:I) := location (c i) (s i) (z i)

def vertex {I : Type*} (p : I→Point) (i:I) := p i ∉ convexHull ℝ (range (fun j : {j:I // j≠i}=>p j))

def changed {I : Type*} (c : I→Point) (s : I→ℝ) (τ : ℝ) : Set (I→Point) :=
  {z | ∃ i,¬(vertex (site c s z) i ↔ vertex (site c (fun j=>positiveScale (s j) τ) z) i)}

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

theorem scaled {p : Point} {s K : ℝ} (h : boxed p K) (hs : 0≤s) :
    boxed (s • p) (s*K) :=by
  constructor <;> change |s*_|≤s*K <;> rw [abs_mul,abs_of_nonneg hs]
  exacts [mul_le_mul_of_nonneg_left h.1 hs,mul_le_mul_of_nonneg_left h.2 hs]

theorem shifted {a p : Point} {u K s : ℝ} (ha : boxed a u) (hp : boxed p K) (hs : 0≤s)
    (hs' : s≤1) : boxed (location a s p) (u+K) :=by
  have ps:=scaled hp hs
  have hk : 0≤K:=(abs_nonneg _).trans hp.1
  have scale : s*K≤K :=(mul_le_mul_of_nonneg_right hs' hk).trans_eq (one_mul _)
  exact ⟨(abs_add_le _ _).trans (add_le_add ha.1 (ps.1.trans scale)),
    (abs_add_le _ _).trans (add_le_add ha.2 (ps.2.trans scale))⟩

theorem change_bound {I : Type*} [Fintype I] (c : I→Point) (s : I→ℝ) {U s₀ b τ : ℝ}
    (q : ℕ) (qn : 0<q) (n : 4≤Fintype.card I) (U₀ : 0≤U)
    (centres : ∀i,boxed (c i) U) (s₀p : 0<s₀) (bp : 0<b) (τp : 0<τ) (τ₁ : τ≤1)
    (precision : 32*τ*(U+((q:ℝ)+2))^2 ≤ s₀^2*b^2)
    (scale : ∀i,s i=0 ∨ s₀≤s i) (scale_max : ∀i,s i≤1)
    (pairs : ∀ i j,i≠j → s i=0 → s j=0 → (s₀*b)^2≤sqDist (c i) (c j))
    (anchors : ∀ i j k,i≠j → i≠k → j≠k → s i=0 → s j=0 → s k=0 → s₀^2*b^2 < |orient (c i) (c j) (c k)|) :
    (Measure.pi (fun _ : I=>standardPair)).real (changed c s τ) ≤
       (Fintype.card I:ℝ)^3*(b^2+b)+(Fintype.card I:ℝ)/2^q :=by
  let J : ℝ := U+(q+2:ℝ)
  have jp : 0<J :=by dsimp [J];positivity
  have sub : changed c s τ ⊆ HullJitterUnion.bad c s (s₀^2*b^2) ∪ {z | ∃ i,z i ∉ HullJitterTail.cube q} :=by
    rintro z ⟨i,diff⟩
    by_contra ex
    have margins : z∉HullJitterUnion.bad c s (s₀^2*b^2) := fun h=>ex (Or.inl h)
    have box : z∉{z : I→Point | ∃ i,z i∉HullJitterTail.cube q} := fun h=>ex (Or.inr h)
    have draw (i:I) : boxed (z i) (q+2:ℝ) :=by
      have inside : z i ∈ HullJitterTail.cube q := by by_contra h;exact box ⟨i,h⟩
      exact ⟨abs_le.mpr ⟨inside.1.1.le,inside.1.2⟩,abs_le.mpr ⟨inside.2.1.le,inside.2.2⟩⟩
    let p := site c s z
    let d (i:I) : Point := if s i=0 then τ • z i else 0
    have actual (i:I) : p i+d i = site c (fun j=>positiveScale (s j) τ) z i :=by
      by_cases h : s i=0 <;> simp [p,site,d,h,location,positiveScale]
    have base (i:I) : boxed (p i) J := by
      have ss : 0≤s i := (scale i).elim (fun e=>e.ge) (fun e=>s₀p.le.trans e)
      exact shifted (centres i) (draw i) ss (scale_max i)
    have move (i:I) : boxed (d i) (τ*J) :=by
      by_cases h:s i=0
      · rw [show d i=τ • z i by simp [d,h]]
        apply scaled _ τp.le
        exact ⟨(draw i).1.trans (by dsimp [J];linarith),(draw i).2.trans (by dsimp [J];linarith)⟩
      · rw [show d i=0 by simp [d,h]]
        simp only [boxed,Prod.fst_zero,Prod.snd_zero,abs_zero,and_self]
        exact mul_nonneg τp.le jp.le
    have gap (a b' k : I) (ab:a≠b') (ak:a≠k) (bk:b'≠k) : s₀^2*b^2 < |orient (p a) (p b') (p k)| :=by
      by_contra! h
      exact margins ⟨a,b',k,ab,ak,bk,h⟩
    have stab:=preserve_labels p d n jp τp.le τ₁ (show 0<s₀^2*b^2 by positivity) precision base move gap i
    apply diff
    simpa only [vertex,actual] using stab
  calc _ ≤ _ :=measureReal_mono sub
       _ ≤ _ :=measureReal_union_le _ _
       _ ≤ _ :=add_le_add (HullJitterUnion.all_triples c s s₀p bp scale pairs anchors) (HullJitterTail.many q qn)

theorem probability_error {I : Type*} [Fintype I] (c : I→Point) (s : I→ℝ) (τ : ℝ)
    (A B : Set (I→Point)) (agree : ∀ z,z∉changed c s τ → (z∈A ↔ z∈B)) :
    let P:=Measure.pi (fun _ : I=>standardPair)
    |P.real A-P.real B| ≤ P.real (changed c s τ) :=by
  intro P
  have sub₁ : A⊆B ∪ changed c s τ :=by intro z hz;by_cases h:z∈changed c s τ;exact Or.inr h;exact Or.inl ((agree z h).mp hz)
  have sub₂ : B⊆A ∪ changed c s τ :=by intro z hz;by_cases h:z∈changed c s τ;exact Or.inr h;exact Or.inl ((agree z h).mpr hz)
  have lower := (measureReal_mono (μ:=P) sub₁).trans (measureReal_union_le _ _)
  have upper := (measureReal_mono (μ:=P) sub₂).trans (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end MostLikelyDelaunay.HullJitterCoupling
