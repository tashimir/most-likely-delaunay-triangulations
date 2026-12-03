-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankGeometry
import MostLikelyDelaunay.LineDensity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.HasLaw

namespace MostLikelyDelaunay.RankLaw

open MeasureTheory ProbabilityTheory Filter RankGeometry RankPermutations LineDensity
open scoped Function

noncomputable abbrev law (n : ℕ) := Measure.pi (fun _ : Fin n=>gaussianReal 0 1)

theorem injective_ae (n : ℕ) : ∀ᵐ x ∂law n,Function.Injective x := by
  let μ:=gaussianReal 0 1
  let _ : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have ind:=iIndepFun_pi (μ:=fun _ : Fin n=>μ) (X:=fun _=>id) (fun _=>aemeasurable_id)
  have one (i : Fin n) : HasLaw (fun x:Vector n=>x i) μ (law n) :=
    (measurePreserving_eval (fun _ : Fin n=>μ) i).hasLaw
  have none (i j : Fin n) (ne : i≠j) : ∀ᵐ x ∂law n,x i≠x j := by
    have pair:=(ind.indepFun ne).hasLaw_prod (one i) (one j)
    have no : ∀ᵐ z:ℝ×ℝ ∂μ.prod μ,z.1≠z.2 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      filter_upwards with a
      simpa [ne_comm] using μ.ae_ne a
    exact pair.measurePreserving (by fun_prop) |>.quasiMeasurePreserving.ae no
  have all : ∀ᵐ x ∂law n,∀ i j : Fin n,i≠j → x i≠x j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h:i=j
    · exact ae_of_all _ (fun _ h'=>False.elim (h' h))
    · exact (none i j h).mono (fun _ e _=>e)
  filter_upwards [all] with x h i j eqn
  by_contra ne
  exact h i j ne eqn

private theorem rank_mass {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (law n).real (orderEvent π)≤1/(n.factorial:ℝ) := by
  classical
  have uniform (τ : Equiv.Perm (Fin n)) : (law n).real (orderEvent τ)=(law n).real (orderEvent π) := by
    change orderProbability (fun _ : Fin n=>(0:ℝ)) 1 τ=orderProbability _ _ π
    rw [order_integral _ (one_ne_zero : (1:NNReal)≠0),order_integral _ (one_ne_zero : (1:NNReal)≠0)]
    rfl
  have disj : Pairwise (Disjoint on @orderEvent n) := by
    intro ρ τ h
    apply Set.disjoint_left.mpr
    intro x a b
    change StrictMono (x ∘ ρ) at a
    change StrictMono (x ∘ τ) at b
    have unique (σ : Equiv.Perm (Fin n)) (sorted : StrictMono (x ∘ σ)) :
        σ=Tuple.sort x := Tuple.eq_sort_iff.mpr ⟨sorted.monotone,fun i j ij eqn=>
          False.elim ((sorted ij).ne eqn)⟩
    exact h ((unique _ a).trans (unique _ b).symm)
  have bound : (law n).real (⋃ τ : Equiv.Perm (Fin n),orderEvent τ)≤1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [measureReal_iUnion_fintype disj measurable_event] at bound
  simp_rw [uniform] at bound
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at bound
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

theorem convex_relabel {n : ℕ} {p : Fin n→Point} (hp : ConvexPosition p) (π : Equiv.Perm (Fin n)) :
    ConvexPosition (p ∘ π) := by
  intro i
  have e : others (p ∘ π) i=others p (π i) :=by
    ext z
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨π j,fun h=>hj (π.injective h),rfl⟩
    · rintro ⟨k,hk,rfl⟩
      refine ⟨π.symm k,fun eqn=>hk ?_,by simp⟩
      simpa using congrArg π eqn
  rw [e]
  exact hp (π i)

private theorem coverage {n : ℕ} (x y : Vector n) (hx : Function.Injective x) (hy : Function.Injective y)
    (h : ConvexPosition (fun i=>(x i,y i))) :
    ∃ π : Equiv.Perm (Fin n),∃ a:admissible n,
    x∈orderEvent π ∧ y∈orderEvent (a.val.symm.trans π) := by
  let π:=Tuple.sort x
  let τ:=Tuple.sort y
  let σ:=π.trans τ.symm
  have xs : StrictMono (x ∘ π) := (Tuple.monotone_sort x).strictMono_of_injective (hx.comp π.injective)
  have ys : StrictMono (y ∘ τ) := (Tuple.monotone_sort y).strictMono_of_injective (hy.comp τ.injective)
  have yr (i j) : σ i<σ j ↔ y (π i)<y (π j) :=by
    simpa [σ,Function.comp_def] using (ys.lt_iff_lt (a:=σ i) (b:=σ j)).symm
  refine ⟨π,⟨σ,four_runs _ (convex_relabel h π) xs σ yr⟩,xs,?_⟩
  change StrictMono (y ∘ (σ.symm.trans π))
  simpa [σ,Equiv.trans_assoc] using ys

theorem convex_rare (n : ℕ) :
    ((law n).prod (law n)).real {z | ConvexPosition (fun i=>(z.1 i,z.2 i))}
      ≤ (16:ℝ)^n/n.factorial := by
  classical
  let E (z : Equiv.Perm (Fin n) × admissible n) :=
    (orderEvent z.1) ×ˢ (orderEvent (z.2.val.symm.trans z.1))
  have below : ((law n).prod (law n)).real {z | ConvexPosition (fun i=>(z.1 i,z.2 i))}
      ≤ ((law n).prod (law n)).real (⋃ z,E z) := by
    apply ENNReal.toReal_mono (by finiteness)
    apply measure_mono_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (injective_ae n),
      Measure.quasiMeasurePreserving_snd.ae (injective_ae n)] with z hx hy
    intro hc
    obtain ⟨π,a,hx',hy'⟩:=coverage z.1 z.2 hx hy hc
    exact Set.mem_iUnion.mpr ⟨(π,a),hx',hy'⟩
  apply below.trans
  apply (measureReal_iUnion_fintype_le E).trans
  let m:=(n.factorial:ℝ)
  have hm:0<m :=by unfold m;positivity
  have cost (z) : ((law n).prod (law n)).real (E z)≤(1/m)*(1/m) := by
    dsimp only [E]
    rw [measureReal_prod_prod]
    exact mul_le_mul (rank_mass _) (rank_mass _) measureReal_nonneg (by positivity)
  apply (Finset.sum_le_sum (fun z _=>cost z)).trans
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_perm,
    Fintype.card_fin,Nat.cast_mul]
  have cnt : (Fintype.card (admissible n):ℝ) ≤ (16:ℝ)^n := by exact_mod_cast card_all n
  change (m*_)*(1/m*(1/m))≤16^n/m
  field_simp [hm.ne']
  exact cnt

end MostLikelyDelaunay.RankLaw
