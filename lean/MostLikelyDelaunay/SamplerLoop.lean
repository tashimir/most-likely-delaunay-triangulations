-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.RationalMachine
import MostLikelyDelaunay.MarkAxis
import MostLikelyDelaunay.TaylorEvaluation

namespace MostLikelyDelaunay.SamplerLoop
open LayoutCode WordMachine Fold BinaryOps FaceCost
open RationalClearanceBits

def loop [Rep A] [Rep S] (init : Op A S) (ticks : Op A ℕ) (step : Op S S)
    (tr : A→ℕ→S) (W : P) (start : ∀ x,tr x 0=init.val x)
    (next : ∀ x i,i<ticks.val x → step.val (tr x i)=tr x (i+1))
    (small : ∀ x i,i≤ticks.val x → (enc (tr x i)).length≤W.atN ((enc (init.val x)).length+ticks.val x)) :
    Op A S where
  val x:=tr x (ticks.val x)
  tm:=call init.tm ticks.tm (Iterate.machine step.tm W)
  run x:=by
    rw [invoke,init.run,ticks.run]
    let r:=CompileUnary.tally (ticks.val x)
    have size : r.length=ticks.val x := List.length_replicate ..
    have h:=Iterate.trace step.tm W (enc (init.val x)) r (fun i=>enc (tr x i))
      (congrArg enc (start x)) (fun i hi=> (step.run _).trans (congrArg enc (next x i (size ▸ hi))))
      (fun i hi=>by rw [size] at hi ⊢;exact small x i hi)
    rw [size] at h
    exact h

theorem len_pair [Rep A] [Rep B] (x : A) (y : B) :
    (enc (x,y)).length=2*(enc x).length+1+(enc y).length := PackedBase.pair_size ..

theorem len_nat (n : ℕ) : (enc n).length=n := List.length_replicate ..

theorem rat_sizes (r : ℚ) :
    r.num.natAbs.size ≤ (enc r).length ∧ r.den.size ≤ (enc r).length ∧
    (enc r).length ≤ 4*r.num.natAbs.size+r.den.size+3 := by
  change _ ∧ _ ∧ (enc (SiteRead.fraction r)).length≤_
  change r.num.natAbs.size ≤ (enc (SiteRead.fraction r)).length ∧
    r.den.size ≤ (enc (SiteRead.fraction r)).length ∧ _
  unfold SiteRead.fraction
  split <;> simp only [len_pair]
  all_goals
    simp only [show ∀ n,(enc (N.mk n)).length=n.size from fun n=>Nat.size_eq_bits_len n]
    simp only [Nat.size_zero]
    omega

theorem bounded_enc (r : ℚ) : bounded r (enc r).length :=
  max_le (Nat.le_of_lt ((Nat.size_le).1 (rat_sizes r).1)) (Nat.le_of_lt ((Nat.size_le).1 (rat_sizes r).2.1))

theorem enc_bounded {r : ℚ} {b : ℕ} (h : bounded r b) : (enc r).length ≤ 5*b+8 := by
  have hh:=max_le_iff.mp h
  have more : (2:ℕ)^b<2^(b+1):=Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b)
  have u:=Nat.size_le.mpr (hh.1.trans_lt more)
  have d:=Nat.size_le.mpr (hh.2.trans_lt more)
  have le:=(rat_sizes r).2.2
  omega

def rational : Op ℕ ℚ :=
  let R := RationalMachine.lift ((var.pair (konst (N.mk 0))).pair (konst (N.mk 1)))
    (fun z : N=>(z.n:ℚ)) (by intro z;exact ⟨Nat.one_ne_zero,by change ((z.n:ℚ)-0)/1=_;simp⟩)
  MarkAxis.binary.comp R

end MostLikelyDelaunay.SamplerLoop
