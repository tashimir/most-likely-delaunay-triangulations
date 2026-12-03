-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.SamplerSearch

namespace MostLikelyDelaunay.Sampler
open LayoutCode SamplerSearch SamplerLoop SamplerEvaluator
open NormalSearch NormalQuantiles NormalSampler
open RationalClearanceBits PlacementCostExpr FaceCost

private theorem powBound (s : ℕ) : bounded ((2:ℚ)^s) s := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using nat_bounded (show (2:ℕ)^s≤2^s from le_rfl)

private theorem absBound {a : ℤ} {K s : ℕ} (fits : |a|+(K:ℤ)≤K*2^s) :
    bounded (Dyadic.value ⟨a,s⟩) (K+s+s) := by
  have ab : a.natAbs≤K*2^s:=by
    exact_mod_cast (show (a.natAbs:ℤ)≤(K:ℤ)*2^s by rw [Int.natCast_natAbs];linarith)
  have num : bounded (a:ℚ) (K+s) := by
    simp only [bounded,RationalClearance.height,Rat.num_intCast,Rat.den_intCast,max_le_iff,pow_add]
    exact ⟨ab.trans (Nat.mul_le_mul_right (2^s) Nat.lt_two_pow_self.le),
      Nat.one_le_of_lt (by positivity)⟩
  exact divide num (powBound s)

private def fuelBound : P := .times (.k 100) (.plus .var (.k 2))
private def init : Op (ℕ×ℕ) S := fst.pair (snd.pair ((konst 0).pair ((fst.comp cut).comp rational)))

private theorem start (q j : ℕ) : st q j ⟨0,0⟩=init.val (q,j) := by
  change (q,j,(0:ℤ)/(2:ℚ)^0,(cutoff q:ℚ)/2^0)=(q,j,(0:ℚ),(cutoff q:ℚ))
  simp

private theorem room (q j i : ℕ) (hi : i≤depth q) :
    (enc (step.val^[i] (st q j ⟨0,0⟩))).length ≤
      fuelBound.atN ((enc (init.val (q,j))).length+depth q) := by
  rw [trace]
  let z:=search (evaluator q) (target q j) (tol q) (cutoff q) 0 0 i
  obtain ⟨_,hs,hf⟩:=budget (evaluator q) (target q j) (tol q) (cutoff q) 0 0 i (by simp)
  change z.point.level≤0+i at hs
  change |z.point.num|+(cutoff q:ℤ)≤(cutoff q:ℤ)*2^z.point.level at hf
  have hpos:=enc_bounded (absBound hf)
  have hr:=enc_bounded (divide (nat_bounded (n:=cutoff q) (Nat.lt_two_pow_self.le)) (powBound z.point.level))
  change (enc (rad q z.point.level)).length≤_ at hr
  change (enc (q,j,z.point.value,rad q z.point.level)).length≤_
  change (enc z.point.value).length≤_ at hpos
  change (enc (q,j,z.point.value,rad q z.point.level)).length≤
    fuelBound.atN ((enc (q,j,(0:ℚ),(cutoff q:ℚ))).length+depth q)
  simp only [len_pair,len_nat,fuelBound,P.atN,depth,cutoff] at *
  omega

def representative : Op (ℕ×ℕ) ℚ :=
  let run:= loop init (fst.comp levels) step (fun p i=>step.val^[i] (st p.1 p.2 ⟨0,0⟩)) fuelBound
    (fun p=>start p.1 p.2)
    (fun p i _=> (Function.iterate_succ_apply' ..).symm)
    (fun p i h=>by
      change i≤levels.val p.1 at h
      change _≤fuelBound.atN ((enc (init.val p)).length+levels.val p.1)
      rw [levels_val] at h ⊢
      exact room p.1 p.2 i h)
  run.R.R.L

theorem correct (q j : ℕ) : representative.val (q,j)=abscissa q j := by
  change (step.val^[levels.val q] (st q j ⟨0,0⟩)).2.2.1=_
  rw [levels_val,trace]
  rfl

theorem machine_correct (q j : ℕ) :
    (WordMachine.execute representative.tm (enc (q,j)) []).val=enc (abscissa q j) :=
  (representative.run (q,j)).trans (congrArg enc (correct q j))

end MostLikelyDelaunay.Sampler
