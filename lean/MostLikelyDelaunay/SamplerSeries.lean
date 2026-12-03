-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.SamplerLoop

namespace MostLikelyDelaunay.SamplerSeries
open LayoutCode RationalMachine SamplerLoop FaceCost
open TaylorEvaluation TaylorIntegral RationalClearanceBits
open scoped BigOperators

def term (r : ℚ) (i : ℕ) : ℚ :=
  ((-1/2:ℚ)^i / i.factorial) * (r^(2*i+1)/(2*i+1:ℕ))

def partialSum (r : ℚ) (n : ℕ) := ∑ i ∈ Finset.range n, term r i

theorem term_next (r : ℚ) (i : ℕ) :
    term r (i+1) =
      -(term r i)*r*r*(2*(i:ℚ)+1)/(2*((i:ℚ)+1)*(2*(i:ℚ)+3)) := by
  unfold term
  rw [Nat.factorial_succ,pow_succ,show 2*(i+1)+1=(2*i+1)+2 by omega,pow_add r]
  push_cast
  have hd : (i.factorial:ℚ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero i)
  field_simp
  ring

theorem sum_value (r : ℚ) (n : ℕ) :
    PlacementCostExpr.val (terms r n) = partialSum r n := by
  cases n with
  | zero=>simp [terms,PlacementCostExpr.val,partialSum]
  | succ k=>exact eval_spec k r

private theorem partialBound (r : ℚ) (i : ℕ) :
    bounded (partialSum r i) ((4*i^2+6*i+1)*((enc r).length+2*i+4)) := by
  have z:=(PlacementCostExpr.safe (terms r i) (leaves r _ i (bounded_enc r))).1
  rw [sum_value,node_count] at z
  exact z

abbrev S := ℚ × ℕ × ℚ × ℚ
def state (r : ℚ) (i : ℕ) : S := (r,i,partialSum r i,term r i)

def step : Op S S :=
  let r : Op S ℚ := fst
  let i : Op S ℕ := snd.L
  let a : Op S ℚ := snd.R.L
  let t : Op S ℚ := snd.R.R
  let two : Op S ℚ := konst 2
  let j := i.comp rational
  let twice := mul two j
  let num := mul (mul (mul (neg t) r) r) (add twice (konst 1))
  let den := mul (mul two (add j (konst 1))) (add twice (konst 3))
  r.pair ((i.add (konst 1)).pair ((add a t).pair (divQ num den)))

theorem step_ok (r : ℚ) (i : ℕ) : step.val (state r i)=state r (i+1) := by
  change (_,_,partialSum r i+term r i,_) = (r,i+1,partialSum r (i+1),term r (i+1))
  rw [show partialSum r (i+1) = partialSum r i+term r i by simp [partialSum,Finset.sum_range_succ], term_next]
  rfl

private def H : P := let k:=P.plus .var (.k 1)
  .times (.plus (.plus (.times (.k 4) (.times k k)) (.times (.k 6) k)) (.k 1))
    (.plus (.plus .var (.times (.k 2) k)) (.k 4))
private def W : P := .plus (.times (.k 20) (.plus H (.k 2))) (.times (.k 5) (.plus .var (.k 2)))

private theorem room (r : ℚ) (n i : ℕ) (hi : i≤n) :
    (enc (state r i)).length ≤ W.atN ((enc (state r 0)).length+n) := by
  let m:=(enc (state r 0)).length+n
  have le : (enc r).length≤m := by
    dsimp [m,state];rw [len_pair];omega
  have im : i≤m := by dsimp [m];omega
  have h (k : ℕ) (hk : k ≤ i+1) : bounded (partialSum r k) (H.atN m) := by
    apply (partialBound r k).trans
    apply Nat.pow_le_pow_right (by decide)
    simp only [H,P.atN]
    have km : k≤m+1 := by omega
    rw [pow_two]
    gcongr
  have ht := minus (h (i+1) (by omega)) (h i (by omega))
  have iden : partialSum r (i+1)-partialSum r i=term r i := by
    simp [partialSum,Finset.sum_range_succ]
  rw [iden] at ht
  have bs := enc_bounded (h i (by omega))
  have bt := enc_bounded ht
  change (enc (r,i,partialSum r i,term r i)).length≤W.atN m
  simp only [len_pair,len_nat,W,P.atN]

  omega

def sums : Op (ℚ×ℕ) ℚ :=
  let init : Op (ℚ×ℕ) S := fst.pair ((konst 0).pair ((konst 0).pair fst))
  let work:=loop init snd step (fun p i=>state p.1 i) W
    (fun p=>by simp [state,partialSum,term];rfl) (fun p i _=>step_ok p.1 i)
    (fun p i h=>by
      have eqn : init.val p=state p.1 0 := by simp [state,partialSum,term];rfl
      rw [eqn];exact room p.1 p.2 i h)
  work.R.R.L

theorem sums_ok (r : ℚ) (n : ℕ) : sums.val (r,n)=partialSum r n := rfl

end MostLikelyDelaunay.SamplerSeries
