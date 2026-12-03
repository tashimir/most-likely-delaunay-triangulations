-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.FieldGap

open scoped BigOperators

namespace MostLikelyDelaunay.PhaseProduct

theorem product_near_one {ι : Type*} (S : Finset ι) (f e : ι → ℝ)
    (he : ∀ i ∈ S, |f i - 1| ≤ e i) :
    |(∏ i ∈ S, f i) - 1| ≤ Real.exp (∑ i ∈ S, e i) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have h := he i (Finset.mem_insert_self ..)
    have hT := ih (fun j hj => he j (Finset.mem_insert_of_mem hj))
    have ep : 1+e i ≤ Real.exp (e i) := by linarith [Real.add_one_le_exp (e i)]
    have hf : |f i| ≤ 1+e i := by
      have ab := abs_add_le (f i-1) 1
      rw [sub_add_cancel] at ab
      linarith [abs_of_pos (by norm_num : (0:ℝ)<1)]
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add]
    let p := ∏ j ∈ T, f j
    calc
      |f i*p-1| = |f i*(p-1)+(f i-1)| := by ring_nf
      _ ≤ |f i| * |p-1| + |f i-1| := by simpa only [abs_mul] using abs_add_le (f i*(p-1)) (f i-1)
      _ ≤ (1+e i)*(Real.exp (∑ j ∈ T, e j)-1)+e i :=
        add_le_add (mul_le_mul hf hT (abs_nonneg _) ((abs_nonneg _).trans hf)) h
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right ep (Real.exp_pos (∑ j ∈ T, e j)).le]

theorem linearize {ι : Type*} [Fintype ι] (f b e : ι → ℝ)
    (hf : ∀ i, |f i-1| ≤ e i) (hb : ∀ i, |b i-1| ≤ e i) :
    |(∏ i, f i) - (∏ i, b i) - ∑ i, (f i-b i)| ≤
      (Real.exp (∑ i, e i) - 1) * ∑ i, |f i-b i| := by
  classical
  let mix (S : Finset ι) (i : ι) := if i ∈ S then f i else b i
  let p (S : Finset ι) := ∏ i, mix S i
  let D := Real.exp (∑ i, e i)-1
  have bound (S : Finset ι) :
      |p S - (∏ i, b i) - ∑ i ∈ S, (f i-b i)| ≤ D * ∑ i ∈ S, |f i-b i| := by
    induction S using Finset.induction_on with
    | empty => simp [p,mix]
    | @insert i T hi ih =>
      let tail := ∏ j ∈ Finset.univ.erase i, mix T j
      have gain : p (insert i T) - p T = (f i-b i)*tail := by
        have eqp : (∏ j ∈ Finset.univ.erase i, mix (insert i T) j) = tail := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [mix, (Finset.mem_erase.mp hj).1]
        dsimp only [p]
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
          ← Finset.prod_erase_mul Finset.univ (mix T) (Finset.mem_univ i), eqp]
        dsimp only [tail]
        simp [mix, hi]; ring
      have close : |tail-1| ≤ D := by
        have e0 j := (abs_nonneg _).trans (hb j)
        apply (product_near_one _ (mix T) e ?_).trans
        · exact sub_le_sub_right (Real.exp_le_exp.mpr
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) fun j _ _ => e0 j)) 1
        · intro j _
          by_cases hj : j ∈ T <;> simp [mix,hj,hf,hb]
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have eqn : p (insert i T) - (∏ j, b j) - ((f i-b i) + ∑ j ∈ T, (f j-b j)) =
          (p T - (∏ j, b j) - ∑ j ∈ T, (f j-b j)) + (f i-b i)*(tail-1) := by linarith only [gain]
      rw [eqn]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      nlinarith only [ih, mul_le_mul_of_nonneg_left close (abs_nonneg (f i-b i))]
  simpa [p,mix] using bound Finset.univ

end MostLikelyDelaunay.PhaseProduct
