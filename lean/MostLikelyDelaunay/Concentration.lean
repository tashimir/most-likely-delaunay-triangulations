-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.SampleSize
import MostLikelyDelaunay.Differences
import MostLikelyDelaunay.SamplingSelection

namespace MostLikelyDelaunay.Concentration
open SampleSize SamplingMoments SamplingMaximum SamplingHistogram
open scoped BigOperators
variable {T : Type*} [Fintype T] [DecidableEq T]

theorem histogram [Nonempty T] (p : T→ℝ) (hp : ∀ t,0≤p t) (total : ∑ t,p t=1)
    {ε δ : ℚ} (he : 0<ε) (hd : 0<δ) (small : δ<1) :
    failure p (draws ε δ) ((ε:ℝ)/4) ≤ (δ:ℝ)/2 := by
  classical
  let n:=draws ε δ
  have e : (0:ℝ)<ε := by exact_mod_cast he
  have hscale:=bias_budget he hd small
  have hn : 0<n := Nat.pos_of_ne_zero (fun z=>by change draws ε δ=0 at z;rw [z] at hscale;norm_num at hscale)
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  let F:=maxError p n
  have mean : expect p n F ≤ (ε:ℝ)/8 := (maxError_mean p total hp hn).trans (mean_room he hd small)
  have diff:=Differences.upper_tail p hp total hn F (by positivity : 0<1/(n:ℝ))
    (by positivity : 0<(ε:ℝ)/8) (fun l r a b _=>maxError_change hn p a b l r)
  have loss : failure p n ((ε:ℝ)/4) ≤ expect p n (fun xs => if expect p n F + (ε:ℝ)/8 ≤ F xs then 1 else 0) := by
    apply expect_mono p hp
    intro xs _
    split_ifs with a b b
    · rfl
    · obtain ⟨t,gt⟩:=a
      have h : |frequency n t xs-p t| ≤ F xs :=
        Finset.le_sup' (fun t => |frequency n t xs - p t|) (Finset.mem_univ t)
      linarith
    · norm_num
    · rfl
  have exponent : -(2*((ε:ℝ)/8)^2)/((n:ℝ)*(1/(n:ℝ))^2) = -((n:ℝ)*(ε:ℝ)^2/32) := by
    field_simp;ring
  rw [exponent] at diff
  exact loss.trans (diff.trans (tail_budget he hd))

open Classical in
theorem additive_success (p : Option T→ℝ) (hp : ∀ t,0≤p t) (total : ∑ t,p t=1)
    (trueProb : T→ℝ) (fallback target : T) {ε δ : ℚ}
    (he : 0<ε) (hd : 0<δ) (small : δ<1)
    (rounding : ∀ t, |trueProb t-p (some t)| ≤ (ε:ℝ)/4) :
    1-(δ:ℝ)/2 ≤ expect p (draws ε δ) (fun xs =>
      if trueProb target-(ε:ℝ)≤trueProb (EmpiricalSelection.validMode xs fallback) then 1 else 0) := by
  classical
  let n:=draws ε δ
  let good (xs : List (Option T)) : ℝ := if trueProb target-(ε:ℝ)≤trueProb (EmpiricalSelection.validMode xs fallback) then 1 else 0
  let bad (xs : List (Option T)) : ℝ := if ∃ t,(ε:ℝ)/4 < |frequency n t xs-p t| then 1 else 0
  have cover : 1≤expect p n good+expect p n bad := by
    rw [←expect_add,←expect_const p total n 1]
    apply expect_mono p hp
    intro xs len
    by_cases h : ∃ t,(ε:ℝ)/4 < |frequency n t xs-p t|
    · simp only [bad,h,ite_true,good]; split <;> norm_num
    · have countSame (t : T) (ys : List (Option T)) :
          @List.count (Option T) instBEqOfDecidableEq (some t) ys=ys.count (some t) := by
        induction ys with
        | nil=>rfl
        | cons a ys ih=>
          by_cases eq:a=some t
          · subst a;simpa using ih
          · simpa [eq] using ih
      have sample (t : T) : |p (some t)-(xs.count (some t):ℝ)/xs.length|≤(ε:ℝ)/4 := by
        rw [abs_sub_comm,len]
        exact le_of_not_gt (fun gt=>h ⟨some t,by simpa only [frequency,countSame] using gt⟩)
      have win:=SamplingGuarantees.additive xs fallback trueProb (fun t=>p (some t)) (ε:ℝ) target rounding sample
      simp only [good,win,ite_true,bad,h,ite_false,add_zero,le_refl]
  have risk:expect p n bad≤(δ:ℝ)/2:=histogram p hp total he hd small
  change 1-(δ:ℝ)/2≤expect p n good
  linarith

end MostLikelyDelaunay.Concentration
