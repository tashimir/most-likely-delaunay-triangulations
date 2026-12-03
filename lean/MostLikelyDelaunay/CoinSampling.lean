-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.DifferencesLaw
import MostLikelyDelaunay.FairCoins

namespace MostLikelyDelaunay.CoinSampling
open FairCoins SamplingMoments
open scoped BigOperators

def blocks (n b : ℕ) : Tape (n*b) ≃ (Fin n → Tape b) where
  toFun w i j:=w (finProdFinEquiv (i,j))
  invFun z k:=let ij:=finProdFinEquiv.symm k; z ij.1 ij.2
  left_inv w:=by funext k; exact congrArg w (finProdFinEquiv.apply_symm_apply k)
  right_inv z:=by funext i j; simp

def draws {T : Type*} {b : ℕ} (n : ℕ) (f : Tape b→T) (r : Tape (n*b)) : List T :=
  List.ofFn (fun i=>f (blocks n b r i))

noncomputable def law {T : Type*} {b : ℕ} (f : Tape b→T) (a : T) : ℝ :=
  (count (fun w=>f w=a):ℝ)/(2:ℝ)^b

private theorem count_sum {n : ℕ} (A : Tape n→Prop) [DecidablePred A] :
    (count A : ℝ)=∑ w : Tape n, if A w then 1 else 0 := by
  classical
  simp only [count,Finset.sum_boole,Nat.cast_inj]
  apply congrArg Finset.card
  ext w
  simp

private theorem uniform_total (b : ℕ) : (∑ _ : Tape b,1/(2:ℝ)^b)=1 := by
  rw [Finset.sum_const,Finset.card_univ,tapes,nsmul_eq_mul]
  push_cast
  field_simp

variable {T : Type*} [Fintype T] {b : ℕ}

omit [Fintype T] in
theorem law_nonneg (f : Tape b→T) (a : T) : 0≤law f a := by unfold law; positivity

private theorem weighted (f : Tape b→T) (g : T→ℝ) :
    (∑ a,law f a*g a)=∑ w : Tape b,(1/(2:ℝ)^b)*g (f w) := by
  classical
  have atoms (a : T) : law f a=∑ w : Tape b,if f w=a then 1/(2:ℝ)^b else 0 := by
    rw [law,count_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> simp
  simp only [atoms,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem law_total (f : Tape b→T) : ∑ a,law f a=1 := by
  simpa only [mul_one,uniform_total] using weighted f (fun _=>1)

private theorem mapped (f : Tape b→T) (n : ℕ) (h : List T→ℝ) :
    expect (law f) n h = expect (fun _ : Tape b=>1/(2:ℝ)^b) n (fun ws=>h (ws.map f)) := by
  induction n generalizing h with
  | zero=>rfl
  | succ n ih=>
    rw [expect,weighted,expect]
    apply Finset.sum_congr rfl
    intro w _
    rw [ih]
    rfl

theorem trials (n : ℕ) (f : Tape b→T) (A : List T→Prop) [DecidablePred A] :
    (count (fun r : Tape (n*b)=>A (draws n f r)):ℝ)/(2:ℝ)^(n*b)=
      expect (law f) n (fun xs=>if A xs then 1 else 0) := by
  classical
  rw [mapped,DifferencesLaw.product_expectation _ (fun _=>by positivity) (uniform_total b),count_sum]
  let payoff (z : Fin n→Tape b) := if A (List.ofFn (fun i=>f (z i))) then (1:ℝ) else 0
  have reindex : (∑ r : Tape (n*b), if A (draws n f r) then (1:ℝ) else 0)=∑ z,payoff z :=
    (blocks n b).sum_comp payoff
  rw [reindex,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  rw [List.map_ofFn]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_pow,one_pow,←pow_mul,
    Nat.mul_comm b n]
  change payoff z / _ = payoff z * (1/_)
  ring

end MostLikelyDelaunay.CoinSampling
