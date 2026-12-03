-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullJitterBits
import MostLikelyDelaunay.HullCyclicCoupling

namespace MostLikelyDelaunay.HullTheoremJitter
open MeasureTheory ProbabilityTheory Set IncirclePolynomial HullLabelDecoder HullCyclic
open HullAntiConcentration HullJitterBall HullJitterGuard
open HullJitterCoupling HullJitterBits

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

private theorem majorant (n : ℕ) : (n:ℝ) ≤ 2^n := by
  exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le

set_option maxHeartbeats 800000 in

theorem replace_boundary {A J : Type*} [Fintype A] [Fintype J] (c : A ⊕ J → Point)
    (s : A ⊕ J → ℝ) (U k h n : ℕ) (hn : Fintype.card (A ⊕ J) = n) (num : 1 ≤ n) {s₀ β : ℝ}
    (scale_bits : 1/(2:ℝ)^k ≤ s₀) (error_bits : 1/(2:ℝ)^h ≤ β) (small : β ≤ 1)
    (lower : s₀ ≤ 1) (scale : ∀ i, s i = 0 ∨ s₀ ≤ s i) (cap : ∀ i, s i ≤ 1)
    (centres : ∀ i, boxed (c i) U)
    (separate : ∀ i j, i ≠ j → s i = 0 → s j = 0 → 1 ≤ sqDist (c i) (c j))
    (anchors : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → s i = 0 → s j = 0 → s l = 0 →
      1 ≤ |orient (c i) (c j) (c l)|) (s' : A ⊕ J → ℝ)
    (hs' : ∀ i, s' i = positiveScale (s i) (jitter U k h n : ℝ)) (hb : Boundary A J) :
    |(Measure.pi (fun _ : A ⊕ J => standardPair)).real {z | realizes (site c s z) hb} -
      (Measure.pi (fun _ : A ⊕ J => standardPair)).real {z | realizes (site c s' z) hb}| < β := by
  obtain rfl : s' = fun i => positiveScale (s i) (jitter U k h n : ℝ) := funext hs'
  subst hn
  let N := Fintype.card (A ⊕ J)
  have np : (1:ℝ) ≤ N := by exact_mod_cast num
  have positive : 0 < (N:ℝ) := by linarith
  have bp : 0 < β := lt_of_lt_of_le (by positivity) error_bits
  have sp : 0 < s₀ := lt_of_lt_of_le (by positivity) scale_bits
  let b := β/(100*(N:ℝ)^3)
  have bpos : 0 < b := by dsimp [b]; positivity
  have den : (100:ℝ) ≤ 100*N^3 := by nlinarith only [one_le_pow₀ (n:=3) np]
  have bsmall : b < 1 := by apply (div_lt_one (by positivity)).mpr; linarith
  have ball : 1/(2:ℝ)^(ballBits h N) ≤ b := by
    have eq : (2:ℝ)^(ballBits h N) = 2^h*128*(2^N)^3 := by
      unfold ballBits; rw [Nat.mul_comm 3 N,pow_add,pow_add,pow_mul]; norm_num
    rw [eq,show b = β/(100*(N:ℝ)^3) from rfl,le_div_iff₀ (by positivity)]
    calc _ ≤ (1/(2:ℝ)^h) := by
           have big := pow_le_pow_left₀ positive.le (majorant N) 3
           field_simp
           nlinarith only [big,show 0 ≤ ((2:ℝ)^N)^3 by positivity]
         _ ≤ _ := error_bits
  let q := tailBits h N
  have tail : (N:ℝ)/(2:ℝ)^q ≤ b := by
    apply le_trans _ ball
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp [q,tailBits]; rw [pow_add,pow_add,pow_one]
    nlinarith only [mul_le_mul_of_nonneg_right (majorant N)
      (show 0 ≤ (2:ℝ)^(ballBits h N) by positivity),
      show 0 ≤ (2:ℝ)^(ballBits h N)*2^N by positivity]
  have R : (U:ℝ)+((q:ℝ)+2) = (radius U h N:ℕ) := by simp [radius,q]; ring
  have dy := HullJitterTail.dyadic k (ballBits h N) (radius U h N) scale_bits ball
    (show (U:ℝ)+((q:ℝ)+2) ≤ 2^(radius U h N) from R ▸ majorant _) (by positivity)
  let τ := jitter U k h N
  change 0 < τ ∧ τ ≤ 1 ∧ _ at dy
  have step : 32*(τ:ℝ)*((U:ℝ)+((q:ℝ)+2))^2 ≤ s₀^2*b^2 := dy.2.2
  have gap : s₀*b < 1 := by nlinarith only [mul_le_mul_of_nonneg_right lower bpos.le,bsmall]
  have sq : (s₀*b)^2 < 1 := by
    simpa using (pow_lt_pow_left₀ gap (by positivity) (show 2 ≠ 0 by decide))
  have applied := HullCyclicCoupling.boundary_probability c s q
    (by unfold q tailBits; omega) (Nat.cast_nonneg U) centres sp bpos
    (show 0 < (τ:ℝ) by exact_mod_cast dy.1) (show (τ:ℝ) ≤ 1 by exact_mod_cast dy.2.1) step
    scale cap (fun i j e ai aj => sq.le.trans (separate i j e ai aj))
    (fun i j l e f g ai aj al =>
      (show s₀^2*b^2 < 1 by rwa [← mul_pow]).trans_le (anchors i j l e f g ai aj al)) hb
  have one : b ≤ β/100 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left den bp.le]
  have two : (N:ℝ)^3*b = β/100 := by dsimp [b]; field_simp
  have budget : (N:ℝ)^3*(b^2+b)+(N:ℝ)/2^q < β := by
    have v : b^2 ≤ b := by nlinarith only [mul_nonneg bpos.le (sub_nonneg.mpr bsmall.le)]
    nlinarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ (N:ℝ)^3 by positivity),two,tail,one,bp]
  exact applied.trans_lt budget

theorem agree_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (E F B : Set Ω) (agree : ∀ z, z ∉ B → (z ∈ E ↔ z ∈ F)) :
    |P.real E - P.real F| ≤ P.real B := by
  have sub₁ : E ⊆ F ∪ B := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inr h
    · exact Or.inl ((agree z h).mp hz)
  have sub₂ : F ⊆ E ∪ B := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inr h
    · exact Or.inl ((agree z h).mpr hz)
  have lower := (measureReal_mono (μ := P) sub₁).trans (measureReal_union_le _ _)
  have upper := (measureReal_mono (μ := P) sub₂).trans (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def collinear {I : Type*} (c : I → Point) (s : I → ℝ) : Set (I → Point) :=
  {z | ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ orient (site c s z i) (site c s z j) (site c s z l) = 0}

theorem general_null {I : Type*} [Fintype I] (c : I → Point) (s : I → ℝ) {s₀ : ℝ}
    (hs : 0 < s₀) (hs1 : s₀ ≤ 1) (scale : ∀ i, s i = 0 ∨ s₀ ≤ s i)
    (separate : ∀ i j, i ≠ j → s i = 0 → s j = 0 → 1 ≤ sqDist (c i) (c j))
    (anchors : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → s i = 0 → s j = 0 → s l = 0 →
      1 ≤ |orient (c i) (c j) (c l)|) :
    (Measure.pi (fun _ : I => standardPair)).real (collinear c s) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  let K : ℝ := (Fintype.card I:ℝ)^3
  have K0 : 0 ≤ K := by show 0 ≤ (Fintype.card I:ℝ)^3; positivity
  let b : ℝ := min (1/2) (ε/(2*(K+1)))
  have bpos : 0 < b := lt_min (by norm_num) (div_pos hε (by linarith))
  have b1 : b ≤ 1/2 := min_le_left _ _
  have bε : b ≤ ε/(2*(K+1)) := min_le_right _ _
  have gap : s₀*b < 1 := by nlinarith
  have sq : (s₀*b)^2 < 1 := by
    simpa using (pow_lt_pow_left₀ gap (by positivity) (show 2 ≠ 0 by decide))
  have sub : collinear c s ⊆ HullJitterUnion.bad c s (s₀^2*b^2) := by
    rintro z ⟨i, j, l, ij, il, jl, h0⟩
    refine ⟨i, j, l, ij, il, jl, ?_⟩
    have e : orient (HullJitterTriples.location (c i) (s i) (z i))
        (HullJitterTriples.location (c j) (s j) (z j))
        (HullJitterTriples.location (c l) (s l) (z l)) = 0 := h0
    rw [e, abs_zero]
    positivity
  have bound := HullJitterUnion.all_triples c s hs bpos scale
    (fun i j e ai aj => sq.le.trans (separate i j e ai aj))
    (fun i j l e f g ai aj al =>
      (show s₀^2*b^2 < 1 by rwa [← mul_pow]).trans_le (anchors i j l e f g ai aj al))
  have K1 : 0 < 2*(K+1) := by linarith
  have h2 : b*(2*(K+1)) ≤ ε := (le_div_iff₀ K1).mp bε
  have v : b^2 ≤ b := by nlinarith
  have h1 : K*(b^2+b) ≤ b*(2*(K+1)) := by nlinarith
  calc (Measure.pi (fun _ : I => standardPair)).real (collinear c s)
      ≤ (Measure.pi (fun _ : I => standardPair)).real
          (HullJitterUnion.bad c s (s₀^2*b^2)) := measureReal_mono sub
    _ ≤ K*(b^2+b) := bound
    _ ≤ 0+ε := by linarith

end MostLikelyDelaunay.HullTheoremJitter
