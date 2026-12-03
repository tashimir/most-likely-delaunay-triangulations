-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LineReflection
import MostLikelyDelaunay.LineFourBounds

noncomputable section

namespace MostLikelyDelaunay.LineExact

open MeasureTheory ProbabilityTheory LineDensity LinePath LineReflection

theorem shift {n} (hn : 2≤n) (d : Vector n) (v : NNReal) (a : ℝ) (π : Equiv.Perm (Fin n)) :
    probability (fun i=>d i-a) v π=probability d v π := by
  simp only [probability_eq hn,translate]

theorem symmetric {n} (hn : 2≤n) (d : Vector n) (hd : Monotone d)
    (a : ℝ) (ha : ∀ i, d i.rev+d i=2*a) {v : NNReal} (hv : v≠0) (π : Equiv.Perm (Fin n)) :
    probability d v π ≤ probability d v (Equiv.refl _) := by
  rw [← shift hn d v a π,← shift hn d v a (Equiv.refl _)]
  exact symmetric_centered hn _ (fun _ _ h => sub_le_sub_right (hd h) _) (fun i => by linarith [ha i]) hv π

def kernel {n} (d : Vector n) (v : NNReal) (π : Equiv.Perm (Fin n)) (x : Vector n) :=
  2*factor d x v*Real.cosh (scalar (d ∘ π) x/v)

theorem kernel_integrable {n} (d : Vector n) {v : NNReal} (hv : v≠0) (π : Equiv.Perm (Fin n)) :
    Integrable (kernel d v π) := by
  have eq : kernel d v π=fun x=>density (d ∘ π) v x + density ((fun i=> -d i) ∘ π) v x :=
    funext fun x=>(cosine d hv π x).symm
  rw [eq]; exact (integrable _ _).add (integrable _ _)

theorem paired_integral {n} (hn : 2≤n) (d : Vector n) {v : NNReal} (hv : v≠0) (π : Equiv.Perm (Fin n)) :
    probability d v π+probability d v π =
    ∫ x in cone n, kernel d v π x+kernel d v (reverse π) x := by
  have h : probability d v π=probability d v (reverse π) := by
    rw [probability_eq hn,probability_eq hn,reverse_twice,add_comm]
  calc
    _ = probability d v π+probability d v (reverse π) := congrArg (_+·) h
    _ = _ := by
      rw [path_integral hn _ hv,path_integral hn _ hv,integral_add
        (kernel_integrable _ hv _).restrict (kernel_integrable _ hv _).restrict]
      rfl

theorem four_centered (d : Vector 4) (hd : Monotone d) (sum0 : ∑ i,d i=0)
    {v : NNReal} (hv : v≠0) (π : Equiv.Perm (Fin 4)) :
    probability d v π ≤ probability d v (Equiv.refl _) := by
  have h : probability d v π+probability d v π ≤ probability d v (Equiv.refl _)+probability d v (Equiv.refl _) := by
    rw [paired_integral (by decide) d hv π,paired_integral (by decide) d hv (Equiv.refl _)]
    apply setIntegral_mono_on ((kernel_integrable _ hv _).add (kernel_integrable _ hv _)).restrict
      ((kernel_integrable _ hv _).add (kernel_integrable _ hv _)).restrict (measurable_cone _)
    intro x hx
    let X := scalar (d ∘ π) x
    let Y := scalar (d ∘ reverse π) x
    let A := scalar d x
    let B := -scalar (d ∘ Fin.revPerm) x
    obtain ⟨ha,hb,hmax,hsum⟩ := LineFourBounds.four_range d x hd (show StrictMono x from hx).monotone sum0 π
    change 0≤A at ha
    change 0≤B at hb
    change max |X| |Y|≤max A B at hmax
    change |X|+|Y|≤A+B at hsum
    have vv : 0≤(v:ℝ) := v.coe_nonneg
    have scale (s t : ℝ) : max (s/v) (t/v)=max s t/v := by
      rcases le_total s t with h|h
      · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h vv)]
      · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h vv)]
    have pq := LineFourBounds.pair (x:=X/v) (y:=Y/v) (a:=A/v) (b:=B/v) (div_nonneg ha vv) (div_nonneg hb vv)
      (by simpa only [abs_div,abs_of_nonneg vv,scale] using div_le_div_of_nonneg_right hmax vv)
      (by simpa only [abs_div,abs_of_nonneg vv,←add_div] using div_le_div_of_nonneg_right hsum vv)
    dsimp only [B] at pq
    rw [neg_div,Real.cosh_neg] at pq
    change 2*factor d x v*Real.cosh (X/v)+2*factor d x v*Real.cosh (Y/v) ≤
      2*factor d x v*Real.cosh (A/v)+2*factor d x v*Real.cosh (scalar (d ∘ Fin.revPerm) x/v)
    rw [←mul_add,←mul_add]
    exact mul_le_mul_of_nonneg_left pq (by unfold factor; positivity)
  linarith

theorem four (d : Vector 4) (hd : Monotone d)
    {v : NNReal} (hv : v≠0) (π : Equiv.Perm (Fin 4)) :
    probability d v π ≤ probability d v (Equiv.refl _) := by
  let a := (∑ i,d i)/4
  rw [←shift (by decide) d v a π,←shift (by decide) d v a (Equiv.refl _)]
  refine four_centered _ (fun _ _ h => sub_le_sub_right (hd h) _) ?_ hv π
  rw [Finset.sum_sub_distrib]
  simp [a]; ring

end MostLikelyDelaunay.LineExact

end
