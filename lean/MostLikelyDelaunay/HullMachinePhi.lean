-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.SamplerSearch

namespace MostLikelyDelaunay.HullMachinePhi
open LayoutCode RationalMachine SamplerLoop SamplerSeries
open NormalSearch FaceCost RationalClearanceBits
open TaylorBounds (degree)

def termsB : Op ℕ ℕ :=
  let square:=(var.pair var).comp CellCandidates.mulU
  (((square.add square).add var).add var).add (konst 8)

theorem termsB_val (b : ℕ) : termsB.val b=degree b+1 := by
  change b*b+b*b+b+b+8=2*b^2+2*b+7+1
  ring

def evalB : Op (ℕ×ℚ) ℚ :=
  let n:=fst.comp termsB
  let a:=(snd.pair n).comp sums
  let c:=((fst.comp rational).pair n).comp sums
  add (konst (1/2)) (divQ a (mul (konst 2) c))

theorem evalB_val (b : ℕ) (x : ℚ) :
    evalB.val (b,x)=NormalScale.approxPhi (TaylorIntegral.integralQ (degree b)) b x := by
  change 1/2+partialSum x (termsB.val b)/(2*partialSum ((b:ℕ):ℚ) (termsB.val b))=_
  rw [termsB_val]
  rfl

theorem evaluator_eq (Q : ℕ) (x : ℚ) :
    NormalSampler.evaluator Q x=evalB.val (Q.size+6,x) := by
  rw [evalB_val];rfl

theorem evaluator_pow (j : ℕ) (x : ℚ) :
    NormalSampler.evaluator (2^j) x=evalB.val (j+7,x) := by
  rw [evaluator_eq,Nat.size_pow]

abbrev S := ℕ×ℕ×ℚ×ℚ×ℚ×ℚ

abbrev In := ℕ×ℕ×ℚ×ℚ×ℕ

def st (b K : ℕ) (v τ : ℚ) (d : NormalSearch.Dyadic) : S := (b,K,v,τ,d.value,(K:ℚ)/(2:ℚ)^d.level)

def step : Op S S :=
  let b : Op S ℕ:=fst
  let K : Op S ℕ:=snd.L
  let v : Op S ℚ:=snd.R.L
  let τ : Op S ℚ:=snd.R.R.L
  let x : Op S ℚ:=snd.R.R.R.L
  let h : Op S ℚ:=snd.R.R.R.R
  let y:=(b.pair x).comp evalB
  let half:=divQ h (konst 2)
  let advance:=BinaryOps.branch (ltQ y v) (add x half) (sub x half)
  BinaryOps.branch (leQ (absQ (sub y v)) τ) var
    (b.pair (K.pair (v.pair (τ.pair (advance.pair half)))))

theorem step_val (b K : ℕ) (v τ x h : ℚ) :
    step.val (b,K,v,τ,x,h) =
      if |evalB.val (b,x)-v|≤τ then (b,K,v,τ,x,h)
      else (b,K,v,τ,if evalB.val (b,x)<v then x+h/2 else x-h/2,h/2) := by
  change (if decide (|evalB.val (b,x)-v|≤τ) then (b,K,v,τ,x,h)
     else (b,K,v,τ,if decide (evalB.val (b,x)<v) then x+h/2 else x-h/2,h/2))=_
  simp only [decide_eq_true_eq]

private theorem go_up (K s : ℕ) (a : ℤ) :
    (NormalSearch.Dyadic.mk a s).value+((K:ℚ)/(2:ℚ)^s)/2=
      (NormalSearch.Dyadic.mk (2*a+K) (s+1)).value := by
  simp only [NormalSearch.Dyadic.value,pow_succ,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  field_simp

private theorem go_down (K s : ℕ) (a : ℤ) :
    (NormalSearch.Dyadic.mk a s).value-((K:ℚ)/(2:ℚ)^s)/2=
      (NormalSearch.Dyadic.mk (2*a-K) (s+1)).value := by
  simp only [NormalSearch.Dyadic.value,pow_succ,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  field_simp

private theorem go_half (K s : ℕ) : ((K:ℚ)/(2:ℚ)^s)/2=(K:ℚ)/(2:ℚ)^(s+1) := by
  simp [pow_succ,div_div]

private theorem kept {x : S} (h : step.val x=x) (n : ℕ) : step.val^[n] x=x := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply,h,ih]

theorem trace (b K : ℕ) (v τ : ℚ) (s : ℕ) (a : ℤ) (n : ℕ) :
    step.val^[n] (st b K v τ ⟨a,s⟩) =
      st b K v τ (search (fun x=>evalB.val (b,x)) v τ K s a n).point := by
  induction n generalizing s a with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply]
    simp only [search]
    split
    next close =>
      have fixed : step.val (st b K v τ ⟨a,s⟩)=st b K v τ ⟨a,s⟩ := by
        unfold st
        rw [step_val,ite_eq_left close]
      rw [fixed,kept fixed]
    next far =>
      split
      next left =>
        have next : step.val (st b K v τ ⟨a,s⟩)=st b K v τ ⟨2*a+K,s+1⟩ := by
          unfold st
          rw [step_val,ite_eq_right far,ite_eq_left left,go_up,go_half]
        exact next ▸ ih (s+1) (2*a+K)
      next right =>
        have next : step.val (st b K v τ ⟨a,s⟩)=st b K v τ ⟨2*a-K,s+1⟩ := by
          unfold st
          rw [step_val,ite_eq_right far,ite_eq_right right,go_down,go_half]
        exact next ▸ ih (s+1) (2*a-K)

private theorem powBound (s : ℕ) : bounded ((2:ℚ)^s) s := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    PlacementCostExpr.nat_bounded (show (2:ℕ)^s≤2^s from le_rfl)

private theorem absBound {a : ℤ} {K s : ℕ} (fits : |a|+(K:ℤ)≤K*2^s) :
    bounded (NormalSearch.Dyadic.value ⟨a,s⟩) (K+s+s) := by
  have ab : a.natAbs≤K*2^s:=by
    exact_mod_cast (show (a.natAbs:ℤ)≤(K:ℤ)*2^s by rw [Int.natCast_natAbs];linarith)
  have num : bounded (a:ℚ) (K+s) := by
    simp only [bounded,RationalClearance.height,Rat.num_intCast,Rat.den_intCast,max_le_iff,pow_add]
    exact ⟨ab.trans (Nat.mul_le_mul_right (2^s) Nat.lt_two_pow_self.le),
      Nat.one_le_of_lt (by positivity)⟩
  exact divide num (powBound s)

private def init : Op In S :=
  let K : Op In ℕ:=snd.L
  fst.pair (K.pair (snd.R.L.pair (snd.R.R.L.pair ((konst 0).pair (K.comp rational)))))

private theorem start (p : In) : st p.1 p.2.1 p.2.2.1 p.2.2.2.1 ⟨0,0⟩=init.val p := by
  change (p.1,p.2.1,p.2.2.1,p.2.2.2.1,(0:ℤ)/(2:ℚ)^0,(p.2.1:ℚ)/(2:ℚ)^0)=
    (p.1,p.2.1,p.2.2.1,p.2.2.2.1,(0:ℚ),(p.2.1:ℚ))
  simp

private def W : P := .plus (.times (.k 30) .var) (.k 29)

private theorem room (p : In) (i : ℕ) (hi : i≤p.2.2.2.2) :
    (enc (step.val^[i] (st p.1 p.2.1 p.2.2.1 p.2.2.2.1 ⟨0,0⟩))).length ≤
      W.atN ((enc (init.val p)).length+p.2.2.2.2) := by
  rw [trace]
  let z:=search (fun x=>evalB.val (p.1,x)) p.2.2.1 p.2.2.2.1 p.2.1 0 0 i
  obtain ⟨_,hs,hf⟩:=budget (fun x=>evalB.val (p.1,x)) p.2.2.1 p.2.2.2.1 p.2.1 0 0 i (by simp)
  change z.point.level≤0+i at hs
  change |z.point.num|+(p.2.1:ℤ)≤(p.2.1:ℤ)*2^z.point.level at hf
  have hx:=enc_bounded (absBound hf)
  have hr:=enc_bounded (divide (PlacementCostExpr.nat_bounded (n:=p.2.1) (Nat.lt_two_pow_self.le))
    (powBound z.point.level))
  change (enc ((p.2.1:ℚ)/(2:ℚ)^z.point.level)).length≤_ at hr
  change (enc z.point.value).length≤_ at hx
  change (enc (p.1,p.2.1,p.2.2.1,p.2.2.2.1,z.point.value,(p.2.1:ℚ)/(2:ℚ)^z.point.level)).length≤
    W.atN ((enc (p.1,p.2.1,p.2.2.1,p.2.2.2.1,(0:ℚ),(p.2.1:ℚ))).length+p.2.2.2.2)
  simp only [len_pair,len_nat,W,P.atN] at *
  omega

private def rounds : Op In ℕ := snd.R.R.R

def phiSearch : Op In ℚ :=
  let run:=loop init rounds step (fun p i=>step.val^[i] (st p.1 p.2.1 p.2.2.1 p.2.2.2.1 ⟨0,0⟩)) W
    (fun p=>start p) (fun p i _=>(Function.iterate_succ_apply' ..).symm)
    (fun p i h=>by
      change i≤p.2.2.2.2 at h
      change _≤W.atN ((enc (init.val p)).length+p.2.2.2.2)
      exact room p i h)
  run.R.R.R.R.L

theorem phiSearch_val (b K : ℕ) (v τ : ℚ) (n : ℕ) :
    phiSearch.val (b,K,v,τ,n)=(search (fun x=>evalB.val (b,x)) v τ K 0 0 n).point.value := by
  change (step.val^[n] (st b K v τ ⟨0,0⟩)).2.2.2.2.1=_
  rw [trace]
  rfl

theorem phiSearch_evaluator (Q K : ℕ) (v τ : ℚ) (n : ℕ) :
    phiSearch.val (Q.size+6,K,v,τ,n)=
      (search (NormalSampler.evaluator Q) v τ K 0 0 n).point.value := by
  have e : (fun x=>evalB.val (Q.size+6,x))=NormalSampler.evaluator Q :=
    funext fun x=>(evaluator_eq Q x).symm
  rw [phiSearch_val,e]

theorem machine_correct (b K : ℕ) (v τ : ℚ) (n : ℕ) :
    (WordMachine.execute phiSearch.tm (enc (b,K,v,τ,n)) []).val=
      enc (search (fun x=>evalB.val (b,x)) v τ K 0 0 n).point.value :=
  (phiSearch.run _).trans (congrArg enc (phiSearch_val b K v τ n))

end MostLikelyDelaunay.HullMachinePhi
