-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.SamplerEvaluator

namespace MostLikelyDelaunay.SamplerSearch
open LayoutCode RationalMachine SamplerLoop SamplerEvaluator
open NormalSearch NormalQuantiles NormalSampler

abbrev S := ℕ×ℕ×ℚ×ℚ
def tol (q : ℕ) : ℚ := 1/(8*(q:ℚ))
def rad (q s : ℕ) : ℚ := (cutoff q:ℚ)/(2:ℚ)^s
def st (q j : ℕ) (d : NormalSearch.Dyadic) : S := (q,j,d.value,rad q d.level)

def step : Op S S :=
  let q : Op S ℕ:=fst
  let j : Op S ℕ:=snd.L
  let x : Op S ℚ:=snd.R.L
  let h : Op S ℚ:=snd.R.R
  let y:=(q.pair x).comp cdf
  let v:=divQ (add (j.comp rational) (konst (1/2))) (q.comp rational)
  let b:=divQ (konst 1) (mul (konst 8) (q.comp rational))
  let half:=divQ h (konst 2)
  let advance:=BinaryOps.branch (ltQ y v) (add x half) (sub x half)
  BinaryOps.branch (leQ (absQ (sub y v)) b) var (q.pair (j.pair (advance.pair half)))

theorem step_val (q j : ℕ) (x h : ℚ) :
    step.val (q,j,x,h) =
      if |evaluator q x-target q j|≤tol q then (q,j,x,h)
      else (q,j,if evaluator q x<target q j then x+h/2 else x-h/2,h/2) := by
  change (if decide (|cdf.val (q,x)-target q j|≤tol q) then (q,j,x,h)
     else (q,j,if decide (cdf.val (q,x)<target q j) then x+h/2 else x-h/2,h/2))=_
  simp only [cdf_ok,decide_eq_true_eq]

private theorem go_up (q s : ℕ) (a : ℤ) :
    (Dyadic.mk a s).value+(rad q s)/2=(Dyadic.mk (2*a+cutoff q) (s+1)).value := by
  simp only [Dyadic.value,rad,pow_succ,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  field_simp

private theorem go_down (q s : ℕ) (a : ℤ) :
    (Dyadic.mk a s).value-(rad q s)/2=(Dyadic.mk (2*a-cutoff q) (s+1)).value := by
  simp only [Dyadic.value,rad,pow_succ,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  field_simp

private theorem go_half (q s : ℕ) : rad q s/2=rad q (s+1) := by simp [rad,pow_succ,div_div]

private theorem kept {x : S} (h : step.val x=x) (n : ℕ) : step.val^[n] x=x := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply,h,ih]

theorem trace (q j s : ℕ) (a : ℤ) (n : ℕ) :
    step.val^[n] (st q j ⟨a,s⟩) =
      st q j (search (evaluator q) (target q j) (tol q) (cutoff q) s a n).point := by
  induction n generalizing s a with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply]
    simp only [search]
    split
    next close =>
      have fixed : step.val (st q j ⟨a,s⟩)=st q j ⟨a,s⟩ := by
        unfold st
        rw [step_val,ite_eq_left close]
      rw [fixed,kept fixed]
    next far =>
      split
      next left =>
        have succState : step.val (st q j ⟨a,s⟩)=st q j ⟨2*a+cutoff q,s+1⟩ := by
          unfold st
          rw [step_val,ite_eq_right far,ite_eq_left left,go_up,go_half]
        exact succState ▸ ih (s+1) (2*a+cutoff q)
      next right =>
        have succState : step.val (st q j ⟨a,s⟩)=st q j ⟨2*a-cutoff q,s+1⟩ := by
          unfold st
          rw [step_val,ite_eq_right far,ite_eq_right right,go_down,go_half]
        exact succState ▸ ih (s+1) (2*a-cutoff q)

end MostLikelyDelaunay.SamplerSearch
