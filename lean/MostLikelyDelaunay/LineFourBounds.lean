-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace MostLikelyDelaunay.LineFourBounds

private theorem chord {a b x y : ℝ} (hy : 0≤y) (hb : 0≤b) (hxy : y≤x) (_ha : b≤a)
    (hx : x≤a) (hs : x+y≤a+b) : Real.cosh x+Real.cosh y ≤ Real.cosh a+Real.cosh b := by
  have mono {z w : ℝ} (hz : 0≤z) (hw : z≤w) : Real.cosh z ≤ Real.cosh w :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hz,abs_of_nonneg (hz.trans hw)]; exact hw)
  by_cases hyb : y≤b
  · exact add_le_add (mono (hy.trans hxy) hx) (mono hy hyb)
  let m := (x+y)/2
  let h := (x-y)/2
  let k := m-b
  have hh : 0≤h := by dsimp [h]; linarith
  have hk : h≤k := by dsimp [h,k,m]; linarith
  have fact (t : ℝ) : Real.cosh (m+t)+Real.cosh (m-t)=2*Real.cosh m*Real.cosh t := by
    rw [Real.cosh_add,Real.cosh_sub]; ring
  have le := mul_le_mul_of_nonneg_left (mono hh hk) (show 0≤2*Real.cosh m by positivity)
  rw [←fact h,←fact k] at le
  have eqs : m+h=x ∧ m-h=y ∧ m+k=x+y-b ∧ m-k=b := by
    dsimp [m,h,k]; exact ⟨by ring, by ring, by ring, by ring⟩
  rcases eqs with ⟨e₁,e₂,e₃,e₄⟩
  rw [e₁,e₂,e₃,e₄] at le
  exact le.trans (add_le_add_left (mono (by linarith : 0≤x+y-b) (by linarith : x+y-b≤a)) _)

theorem pair {x y a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (h₁ : max |x| |y| ≤ max a b) (h₂ : |x|+|y|≤a+b) :
    Real.cosh x+Real.cosh y≤Real.cosh a+Real.cosh b := by
  have c := chord (y:=min |x| |y|) (x:=max |x| |y|) (a:=max a b) (b:=min a b)
    (le_min (abs_nonneg _) (abs_nonneg _)) (le_min ha hb) (min_le_max) (min_le_max) h₁
    (by simpa only [max_add_min] using h₂)
  rcases le_total |x| |y| with h|h <;> rcases le_total a b with h'|h' <;>
    simp_all only [max_eq_left,max_eq_right,min_eq_left,min_eq_right,Real.cosh_abs] <;> linarith

def dot (x z : Fin 4 → ℝ) := ∑ i, x i*z i

theorem split_dot (f z : Fin 4 → ℝ) : dot f z = f 0*z 0+f 1*z 1+f 2*z 2+f 3*z 3 := by
  simp [dot,Fin.sum_univ_succ]; ring

theorem four_range (d z : Fin 4 → ℝ) (hd : Monotone d) (hz : Monotone z)
    (sum0 : ∑ i,d i=0) (π : Equiv.Perm (Fin 4)) :
    let c := d ∘ π
    let r := fun i : Fin 4 => i.rev
    let x := dot c z
    let y := dot (c ∘ r) z
    let a := dot d z
    let b := -dot (d ∘ r) z
    0≤a ∧ 0≤b ∧ max |x| |y|≤max a b ∧ |x|+|y|≤a+b := by
  let c := d ∘ π
  let r := fun i : Fin 4 => i.rev
  let x := dot c z
  let y := dot (c ∘ r) z
  let a := dot d z
  let b := -dot (d ∘ r) z
  change 0≤a ∧ 0≤b ∧ max |x| |y|≤max a b ∧ |x|+|y|≤a+b
  have lo {i : Fin 4} : (0:Fin 4) ≤ i := Fin.zero_le _
  have hi {i : Fin 4} : i≤3 := Fin.le_last i
  have row (i : Fin 4) : d 0≤c i ∧ c i≤d 3 := ⟨hd lo,hd hi⟩
  have csum : c 0+c 1+c 2+c 3=0 := by
    have p := Equiv.sum_comp π d
    simp only [Fin.sum_univ_succ] at p sum0
    dsimp [c]; simpa [add_assoc] using p.trans sum0
  have centre : d 0+d 1+d 2+d 3=0 := by simpa [Fin.sum_univ_succ,add_assoc] using sum0
  have ordered (σ : Equiv.Perm (Fin 4)) := (hd.monovary hz).sum_comp_perm_mul_le_sum_mul (σ:=σ)
  have opp : Antitone (d ∘ r) := fun _ _ h => hd (Fin.rev_le_rev.mpr h)
  have low (σ : Equiv.Perm (Fin 4)) := (opp.antivary hz).sum_mul_le_sum_comp_perm_mul (σ:=σ.trans Fin.revPerm)
  have lower (σ : Equiv.Perm (Fin 4)) : -b≤dot (d ∘ σ) z := by
    have h := low σ
    simpa [b,dot,r,Function.comp_def] using h
  have upper (σ : Equiv.Perm (Fin 4)) : dot (d ∘ σ) z≤a := ordered σ
  have lx : -b≤x := lower π
  have ly : -b≤y := lower (Fin.revPerm.trans π)
  have ux : x≤a := upper π
  have uy : y≤a := upper (Fin.revPerm.trans π)
  have span : a+b=(d 3-d 0)*(z 3-z 0)+(d 2-d 1)*(z 2-z 1) := by
    dsimp only [a,b]; rw [split_dot,split_dot]
    change _ + -(d 3*z 0+d 2*z 1+d 1*z 2+d 0*z 3) = _
    ring
  have middle : 0≤(d 2-d 1)*(z 2-z 1) :=
    mul_nonneg (sub_nonneg.mpr (hd (by decide))) (sub_nonneg.mpr (hz (by decide)))
  have factorization : x+y=(c 0+c 3)*(z 0+z 3-z 1-z 2) := by
    dsimp only [x,y]; rw [split_dot,split_dot]
    change _ + (c 3*z 0+c 2*z 1+c 1*z 2+c 0*z 3)=_
    linear_combination (z 1+z 2)*csum
  have endDiff : |c 0+c 3|≤d 3-d 0 := abs_le.mpr (by
    have := row 0; have := row 1; have := row 2; have := row 3
    constructor <;> linarith)
  have gap : |z 0+z 3-z 1-z 2|≤z 3-z 0 := abs_le.mpr (by
    have := hz (a:=0) (b:=1) (by decide); have := hz (a:=0) (b:=2) (by decide)
    have := hz (a:=1) (b:=3) (by decide); have := hz (a:=2) (b:=3) (by decide)
    constructor <;> linarith)
  have sumabs : |x+y|≤a+b := by
    rw [factorization,abs_mul,span]
    exact (mul_le_mul endDiff gap (abs_nonneg _) (sub_nonneg.mpr (hd (by decide)))).trans (le_add_of_nonneg_right middle)
  have diffabs : |x-y|≤a+b := abs_le.mpr ⟨by linarith,by linarith⟩
  have upperabs {u : ℝ} (l : -b≤u) (h : u≤a) : |u|≤max a b :=
    abs_le.mpr ⟨(neg_le_neg (le_max_right ..)).trans l,h.trans (le_max_left ..)⟩
  have positive (f : Fin 4 → ℝ) (hf : Monotone f) (center : f 0+f 1+f 2+f 3=0) : 0≤dot f z := by
    have rearr : ∀ i j : Fin 4, 0≤(f j-f i)*(z j-z i) := by
      intro i j; rcases le_total i j with h|h
      · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hz h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hz h))
    rw [split_dot]
    nlinarith [rearr 0 1,rearr 0 2,rearr 0 3,rearr 1 2,rearr 1 3,rearr 2 3,
      congrArg (fun s : ℝ=>s*(z 0+z 1+z 2+z 3)) center]
  have pb : 0≤b := by
    have norm := positive (fun i=> -d i.rev) (fun _ _ h=>neg_le_neg (opp h)) (by
      change -d 3+ -d 2+ -d 1+ -d 0=0; linarith)
    simpa [dot,b,r,Function.comp_def,neg_mul] using norm
  refine ⟨positive d hd centre,pb,max_le (upperabs lx ux) (upperabs ly uy),?_⟩
  obtain ⟨ls,us⟩ := abs_le.mp sumabs
  obtain ⟨ld,ud⟩ := abs_le.mp diffabs
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy]; linarith
  · rw [abs_of_nonneg hx,abs_of_nonpos hy]; linarith
  · rw [abs_of_nonpos hx,abs_of_nonneg hy]; linarith
  · rw [abs_of_nonpos hx,abs_of_nonpos hy]; linarith

end MostLikelyDelaunay.LineFourBounds

end
