-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.TaylorIntegral
import MostLikelyDelaunay.PlacementCostBinary

namespace MostLikelyDelaunay.TaylorEvaluation
open PlacementCostExpr RationalClearanceBits TaylorIntegral

private def power (x : ℚ) : ℕ → Expr
  | 0 => .atom 1
  | n+1 => .binary .times (power x n) (.atom x)

private def factorial : ℕ → Expr
  | 0 => .atom 1
  | n+1 => .binary .times (.atom (n+1:ℕ)) (factorial n)

private def term (r : ℚ) (i : ℕ) : Expr := .binary .times
  (.binary .divide (power (-1/2) i) (factorial i))
  (.binary .divide (power r (2*i+1)) (.atom (2*i+1:ℕ)))

def terms (r : ℚ) : ℕ → Expr
  | 0 => .atom 0
  | n+1 => .binary .plus (terms r n) (term r n)

private theorem power_spec (x : ℚ) (n : ℕ) : val (power x n)=x^n ∧ nodes (power x n)=2*n+1 := by
  induction n with
  | zero => simp [power,val,nodes]
  | succ n ih =>
    simp only [power,val,nodes,Op.value,ih.1,ih.2,pow_succ,true_and]; omega

private theorem factorial_spec (n : ℕ) : val (factorial n)=(n.factorial:ℚ) ∧ nodes (factorial n)=2*n+1 := by
  induction n with
  | zero => simp [factorial,val,nodes]
  | succ n ih =>
    simp only [factorial,val,nodes,Op.value,ih.1,ih.2,Nat.factorial_succ,Nat.cast_mul]
    exact ⟨True.intro,by omega⟩

theorem eval_spec (k : ℕ) (r : ℚ) : val (terms r (k+1))=integralQ k r := by
  have p (n : ℕ) : val (terms r n)=∑ i ∈ Finset.range n,
      ((-1/2:ℚ)^i / i.factorial) * (r^(2*i+1)/(2*i+1:ℕ)) := by
    induction n with
    | zero => simp [terms,val]
    | succ n ih =>
      simp only [terms,term,val,Op.value,ih,Finset.sum_range_succ,
        (power_spec ..).1,(factorial_spec ..).1]
  exact p (k+1)

theorem node_count (n : ℕ) (r : ℚ) : nodes (terms r n)=4*n^2+6*n+1 := by
  induction n with
  | zero => simp [terms,nodes]
  | succ n ih =>
    simp only [terms,term,nodes,ih,(power_spec ..).2,(factorial_spec ..).2]
    ring

private theorem small_nat {v W : ℕ} (h : v≤W) : bounded (v:ℚ) W :=
  nat_bounded (h.trans (Nat.lt_two_pow_self (n:=W)).le)

private theorem mono {r : ℚ} {a b : ℕ} (h : bounded r a) (le : a≤b) : bounded r b :=
  h.trans (Nat.pow_le_pow_right (by decide) le)

private theorem power_leaves {x : ℚ} {W : ℕ} (hx : bounded x W) (n : ℕ) :
    boundedLeaves W (power x n) := by
  induction n with
  | zero =>
    change 1 ≤ 2^W
    exact Nat.one_le_two_pow
  | succ n ih => exact ⟨ih,hx⟩

private theorem factorial_leaves (i W : ℕ) (hi : i≤W) : boundedLeaves W (factorial i) := by
  induction i with
  | zero =>
    change 1 ≤ 2^W
    exact Nat.one_le_two_pow
  | succ i ih => exact ⟨small_nat hi,ih (by omega)⟩

theorem leaves (r : ℚ) (b n : ℕ) (hr : bounded r b) :
    boundedLeaves (b+2*n+3) (terms r n) := by
  have aux (j W : ℕ) (bj : b+2*j+3≤W) : boundedLeaves W (terms r j) := by
    induction j with
    | zero =>
      change 1≤2^W
      exact Nat.one_le_two_pow
    | succ j ih =>
      have hc : bounded (-1/2:ℚ) W := mono (by unfold bounded RationalClearance.height; decide +kernel : bounded (-1/2:ℚ) 1) (by omega)
      exact ⟨ih (by omega),⟨power_leaves hc _,factorial_leaves _ _ (by omega)⟩,
        power_leaves (mono hr (by omega)) _,small_nat (by omega)⟩
  exact aux n _ le_rfl

theorem bit_evaluation (r : ℚ) (b k : ℕ) (hr : bounded r b) :
    let n := k+1
    let N := 4*n^2+6*n+1
    (binaryEval (terms r n)).val = integralQ k r ∧
      bounded (integralQ k r) (N*(b+2*n+4)) ∧
      (binaryEval (terms r n)).cost ≤ N*tick (N*(b+2*n+4)+1) := by
  dsimp only
  obtain ⟨ev,cost⟩ := binaryEval_spec (terms r (k+1))
  have z := safe (terms r (k+1)) (leaves r b (k+1) hr)
  rw [eval_spec,node_count] at z
  exact ⟨ev.trans (eval_spec k r),z.1,cost.trans z.2⟩

def quotient (n B : ℕ) (r : ℚ) : Expr := .binary .plus (.atom (1/2))
  (.binary .divide (terms r n) (.binary .times (.atom 2) (terms (B:ℚ) n)))

theorem quotient_bit_evaluation (k B b : ℕ) (r : ℚ) (hr : bounded r b) :
    let n := k+1
    let N := 2*(4*n^2+6*n+1)+5
    let W := b+B+2*n+3
    (binaryEval (quotient n B r)).val =
      1/2 + integralQ k r / (2*integralQ k B) ∧
    (binaryEval (quotient n B r)).cost ≤ N*tick (N*(W+1)+1) := by
  dsimp only
  let n:=k+1
  let W:=b+B+2*n+3
  have hnum : boundedLeaves W (terms r n) := leaves r (b+B) n (mono hr (by omega))
  have hden : boundedLeaves W (terms (B:ℚ) n) := leaves _ (b+B) n (small_nat (by omega))
  have half : bounded (1/2:ℚ) W := mono (by unfold bounded RationalClearance.height; decide +kernel : bounded (1/2:ℚ) 1)
    (by dsimp [W];omega)
  have two : bounded (2:ℚ) W := mono (by change 2≤2^1;decide : bounded (2:ℚ) 1)
    (by dsimp [W];omega)
  have full : boundedLeaves W (quotient n B r) := ⟨half,hnum,two,hden⟩
  have count : nodes (quotient n B r)=2*(4*n^2+6*n+1)+5 := by
    simp only [quotient,nodes,node_count];ring
  have h:=safe (quotient n B r) full
  obtain ⟨v,c⟩:=binaryEval_spec (quotient n B r)
  refine ⟨v.trans ?_,c.trans ?_⟩
  · simp only [quotient,val,Op.value,n,eval_spec]
  · rw [count] at h
    exact h.2

end MostLikelyDelaunay.TaylorEvaluation
