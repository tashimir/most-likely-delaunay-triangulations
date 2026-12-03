-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.CycleFormula
import MostLikelyDelaunay.FieldPerturbation

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.CycleRepair

open CellTests FieldLaw FieldResponse Pattern

def OneCycle {ι : Type*} (pred : ι → ι) : Prop :=
  ∀ i j, ∃ n : ℕ, pred^[n] i = j

private theorem boundary {ι : Type*} {pred : ι → ι} (hc : OneCycle pred)
    (s : ι → Bool) {b : Bool} (hb : ∃ i, s i = b) (hn : ∃ j, s j ≠ b) :
    ∃ q, s q = b ∧ s (pred q) ≠ b := by
  obtain ⟨i, hi⟩ := hb
  obtain ⟨j, hj⟩ := hn
  obtain ⟨n, hn⟩ := hc i j
  by_contra! h
  have closed (k : ℕ) : s (pred^[k] i) = b := by
    induction k with
    | zero => exact hi
    | succ k ih => simpa only [Function.iterate_succ_apply'] using h _ ih
  exact hj (hn ▸ closed n)

theorem leading_gain {ι : Type*} [Fintype ι] (pred : ι → ι) (hc : OneCycle pred)
    (s : ι → Bool) (ht : ∃ i, s i = true) (hf : ∃ i, s i = false)
    (w : ι → ℝ) {k : ℝ} (hk : 0 ≤ k) (hw : ∀ i, k ≤ w i) :
    4*k ≤ (∑ i, w i) - ∑ i, signOf (s i)*signOf (s (pred i))*w i := by
  classical
  obtain ⟨i, hi, hi'⟩ := boundary hc s ht (hf.imp fun j hj => by simp [hj])
  obtain ⟨j, hj, hj'⟩ := boundary hc s hf (ht.imp fun u hu => by simp [hu])
  have hij : i ≠ j := by rintro rfl; simp [hi] at hj
  let d (q : ι) := w q - signOf (s q)*signOf (s (pred q))*w q
  have hd (q : ι) : 0 ≤ d q := by
    have := hk.trans (hw q)
    cases hs : s q <;> cases hs' : s (pred q) <;> simp [d,signOf,hs,hs'] <;> linarith
  have hai : s (pred i) = false := by cases h : s (pred i) <;> simp_all
  have haj : s (pred j) = true := by cases h : s (pred j) <;> simp_all
  calc
    4*k ≤ ∑ u ∈ ({i,j} : Finset ι), d u := by
      simp [hij,d,hi,hj,hai,haj,signOf]
      linarith [hw i, hw j]
    _ ≤ ∑ u, d u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hd u)
    _ = _ := by simp only [d, Finset.sum_sub_distrib]

theorem marginal_gain {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (g : LinearCycle ι) (d : ι) (θ : ℝ) (s : ι → Bool) (z : Bool)
    (hc : OneCycle g.predecessor) (hp : Function.Injective g.predecessor)
    (hfix : ∀ q, g.predecessor q ≠ q) (hts : ∃ i, s i = true) (hfs : ∃ i, s i = false)
    {G C₀ C t k : ℝ} (hLip : ∀ x y, |LocalMeans.cdf μ x-LocalMeans.cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ i, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t) (hk : 0 ≤ k)
    (hκ : ∀ q, k ≤ CycleCoefficient.kappa μ (g.a (g.predecessor q)) (g.a q) (g.b q) (g.c q))
    (hsmall : Real.exp (12*C*Fintype.card ι*Truncation.mean μ t) ≤ 3/2) :
    4*k - 2*((12*C*Fintype.card ι*Truncation.mean μ t)^2*
      Real.exp (12*C*Fintype.card ι*Truncation.mean μ t)) - 6*G*|θ| ≤
      normalized μ (withField g d θ) (fun _ => z) - normalized μ (withField g d θ) s := by
  let g₀ := withField g d 0
  let w q := CycleCoefficient.kappa μ (g.a (g.predecessor q)) (g.a q) (g.b q) (g.c q)
  let R := (12*C*Fintype.card ι*Truncation.mean μ t)^2*Real.exp (12*C*Fintype.card ι*Truncation.mean μ t)
  have zero (q : ι) : g₀.field q = 0 := by simp [g₀, withField]
  have est (v : ι → Bool) :
      |normalized μ g₀ v - (1 + ∑ i, signOf (v i)*signOf (v (g.predecessor i))*w i)| ≤ R :=
    CycleFormula.zero_field_cycle μ hsym g₀ v hp hfix zero hLip hG ht hC hCG hGC hbc
  have eg := leading_gain g.predecessor hc s hts hfs w hk hκ
  have ez := (abs_le.mp (est (fun _ => z))).1
  have square : signOf z*signOf z = 1 := by cases z <;> norm_num [signOf]
  simp only [square, one_mul] at ez
  have es := (abs_le.mp (est s)).2
  have field (v : ι → Bool) := FieldPerturbation.small_field_change μ hsym g v d θ hp
    hLip hG ht hC hCG hGC hbc hsmall
  have ez' := (abs_le.mp (field (fun _ => z))).1
  have es' := (abs_le.mp (field s)).2
  change 4*k-2*R-6*G*|θ| ≤ _
  dsimp only [g₀] at ez es
  linarith only [eg,ez,es,ez',es']

end MostLikelyDelaunay.CycleRepair
