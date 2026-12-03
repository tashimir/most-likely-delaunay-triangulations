-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.TaylorEvaluation
import MostLikelyDelaunay.NormalSampler

namespace MostLikelyDelaunay.TaylorCost
open PlacementCostExpr RationalClearanceBits NormalSearch NormalQuantiles
open NormalScale NormalSampler TaylorEvaluation
open TaylorBounds (degree)

private theorem wider {z : ℚ} {b d : ℕ} (h : bounded z b) (le : b≤d) : bounded z d :=
  h.trans (Nat.pow_le_pow_right (by decide) le)

def endpoint (q j t : ℕ) : Expr := .binary .divide
  (.binary .plus (.binary .times (.atom 8) (.atom j)) (.atom t))
  (.binary .times (.atom 8) (.atom q))

def ratio (a : ℤ) (d : ℕ) : Expr := .binary .divide (.atom a) (.atom d)
def twice (a : ℚ) : Expr := .binary .times (.atom 2) (.atom a)
def move (up : Bool) (a : ℤ) (K : ℕ) : Expr :=
  .binary (if up then .plus else .minus) (twice a) (.atom K)

theorem words (a : ℤ) (d K : ℕ) :
    val (ratio a d)=(a:ℚ)/d ∧ val (twice d)=(2*d:ℕ) ∧
    val (move true a K)=((2*a+K:ℤ):ℚ) ∧ val (move false a K)=((2*a-K:ℤ):ℚ) := by
  simp [ratio,twice,move,val,Op.value]

theorem endpoints (q j : ℕ) (hq : 0<q) :
    val (endpoint q j 3)=target q j-1/(8*(q:ℚ)) ∧
    val (endpoint q j 5)=target q j+1/(8*(q:ℚ)) := by
  have qpos : 0<(q:ℚ) := by exact_mod_cast hq
  simp only [endpoint,val,Op.value,target]
  constructor <;> push_cast <;> field_simp <;> ring

def uniformWidth (q : ℕ) := cutoff q+2*depth q+q.size+4
def nodeLimit (q : ℕ) := 2*(4*(degree (normBound q)+1)^2+6*(degree (normBound q)+1)+1)+5
def leafLimit (q : ℕ) := uniformWidth q+uniformWidth q+normBound q+2*(degree (normBound q)+1)+3
def comparisonWidth (q : ℕ) := nodeLimit q*(leafLimit q+1)+9*(uniformWidth q+1)

private theorem tiny (q i : ℕ) (hi : i≤8) : bounded (i:ℚ) (uniformWidth q) := by
  apply nat_bounded
  have : 4≤uniformWidth q := by unfold uniformWidth; omega
  exact (hi.trans (by decide : 8≤2^4)).trans (Nat.pow_le_pow_right (by decide) this)

private theorem state_words (q s : ℕ) (a : ℤ) (hs : s≤depth q)
    (fits : |a|+(cutoff q:ℤ)≤cutoff q*2^s) :
    bounded (a:ℚ) (uniformWidth q) ∧ bounded ((2^s:ℕ):ℚ) (uniformWidth q) ∧
    bounded ((cutoff q:ℕ):ℚ) (uniformWidth q) := by
  have ab : a.natAbs≤cutoff q*2^s:=by
    exact_mod_cast (show (a.natAbs:ℤ)≤(cutoff q:ℤ)*2^s by rw [Int.natCast_natAbs];linarith)
  have an : bounded (a:ℚ) (cutoff q+s) := by
    simp only [bounded,RationalClearance.height,Rat.num_intCast,Rat.den_intCast,max_le_iff,pow_add]
    exact ⟨ab.trans (Nat.mul_le_mul_right (2^s) Nat.lt_two_pow_self.le),Nat.one_le_of_lt (by positivity)⟩
  refine ⟨wider an (by unfold uniformWidth;omega),
    wider (nat_bounded (le_rfl : 2^s≤2^s)) (by unfold uniformWidth;omega),?_⟩
  exact wider (nat_bounded (Nat.lt_two_pow_self (n:=cutoff q)).le) (by unfold uniformWidth;omega)

private theorem endpoint_safe (q j t : ℕ) (hj : j<q) (ht : t≤8) :
    boundedLeaves (uniformWidth q) (endpoint q j t) := by
  have hq := (Nat.lt_size_self q).le
  have h : q.size ≤ uniformWidth q := by unfold uniformWidth;omega
  exact ⟨⟨⟨tiny q 8 le_rfl,wider (nat_bounded (hj.le.trans hq)) h⟩,tiny q t ht⟩,
    tiny q 8 le_rfl,wider (nat_bounded hq) h⟩

private theorem small_cost (q : ℕ) (e : Expr) (h : boundedLeaves (uniformWidth q) e)
    (hn : nodes e≤9) : (binaryEval e).cost ≤ 9*tick (9*(uniformWidth q+1)+1) ∧
    bounded (val e) (comparisonWidth q) := by
  have h':=safe e h
  have size : nodes e*(uniformWidth q+1) ≤ 9*(uniformWidth q+1):=Nat.mul_le_mul_right _ hn
  exact ⟨(binaryEval_spec e).2.trans (h'.2.trans (Nat.mul_le_mul hn
    (tick_mono (Nat.add_le_add_right size 1)))),wider h'.1 (by unfold comparisonWidth; omega)⟩

private theorem cdf_height (q : ℕ) (r : ℚ) (h : bounded r (uniformWidth q+uniformWidth q)) :
    bounded (evaluator q r) (comparisonWidth q) := by
  let B:=normBound q
  let n:=degree B+1
  let W:=leafLimit q
  have bcap : bounded (B:ℚ) (uniformWidth q+uniformWidth q+B) :=
    wider (nat_bounded (Nat.lt_two_pow_self (n:=B)).le) (by omega)
  have sc : boundedLeaves W (terms r n) := leaves r _ _ (wider h
    (Nat.le_add_right (uniformWidth q+uniformWidth q) B))
  have tc : boundedLeaves W (terms (B:ℚ) n) := leaves _ _ _ bcap
  have w1 : 1≤W := by dsimp [W,leafLimit];omega
  have half : bounded (1/2:ℚ) W := wider (by unfold bounded RationalClearance.height;decide +kernel
    : bounded (1/2:ℚ) 1) w1
  have two : bounded (2:ℚ) W := wider (by change 2≤2^1;decide : bounded (2:ℚ) 1) w1
  have full : boundedLeaves W (quotient n B r) := ⟨half,sc,two,tc⟩
  have nval : nodes (quotient n B r)=nodeLimit q := by
    simp only [quotient,nodes,node_count,nodeLimit,n,B];ring
  have v : val (quotient n B r)=evaluator q r := by
    simp only [quotient,val,Op.value,n,eval_spec];rfl
  have res := (safe _ full).1
  rw [v,nval] at res
  exact wider res (by dsimp [comparisonWidth,W];omega)

def branch (q j : ℕ) (y : ℚ) : Option Bool :=
  if (BitArithmetic.less (comparisonWidth q) y (binaryEval (endpoint q j 3)).val).val then some true
  else if (BitArithmetic.less (comparisonWidth q) (binaryEval (endpoint q j 5)).val y).val then some false
  else none

theorem branch_correct (q j : ℕ) (hj : j<q) (y : ℚ) (hy : bounded y (comparisonWidth q)) :
    branch q j y = if |y-target q j|≤1/(8*(q:ℚ)) then none else some (decide (y<target q j)) := by
  have low:= (small_cost q _ (endpoint_safe q j 3 hj (by decide)) (by rfl)).2
  have high:= (small_cost q _ (endpoint_safe q j 5 hj (by decide)) (by rfl)).2
  have band:=endpoints q j (by omega)
  have nonneg : (0:ℚ)≤1/(8*(q:ℚ)):=by positivity
  rw [branch,(binaryEval_spec _).1,(binaryEval_spec _).1,
    BitArithmetic.less_exact _ _ _ hy low,BitArithmetic.less_exact _ _ _ high hy,band.1,band.2]
  generalize ht : 1/(8*(q:ℚ)) = t at nonneg ⊢
  by_cases lo : y<target q j-t
  · have m : y<target q j := by linarith
    have stop : ¬|y-target q j|≤t := fun h=>by linarith only [lo,(abs_le.mp h).1]
    simp [lo,m,stop]
  · by_cases hi : target q j+t<y
    · have m : ¬y<target q j := by linarith
      have stop : ¬|y-target q j|≤t := fun h=>by linarith only [hi,(abs_le.mp h).2]
      simp [lo,hi,m,stop]
    · have stop : |y-target q j|≤t := abs_le.mpr ⟨by linarith,by linarith⟩
      simp [lo,hi,stop]

def stepCost (q j s : ℕ) (a : ℤ) : ℕ :=
  let K := cutoff q
  let d := (2:ℕ)^s
  let r := (binaryEval (ratio a d)).val
  let ans := binaryEval (quotient (degree (normBound q)+1) (normBound q) r)
  let lo := binaryEval (endpoint q j 3)
  let hi := binaryEval (endpoint q j 5)
  (binaryEval (ratio a d)).cost + (binaryEval (twice d)).cost +
    (binaryEval (move true a K)).cost + (binaryEval (move false a K)).cost + lo.cost + hi.cost +
    (BitArithmetic.less (comparisonWidth q) ans.val lo.val).cost +
    (BitArithmetic.less (comparisonWidth q) hi.val ans.val).cost + ans.cost

def perLevel (q : ℕ) := 6*(9*tick (9*(uniformWidth q+1)+1)) + 2*tick (comparisonWidth q) +
  nodeLimit q*tick (nodeLimit q*(leafLimit q+1)+1)

theorem stepCost_bound (q j s : ℕ) (a : ℤ) (hj : j<q) (hs : s≤depth q)
    (fits : |a|+(cutoff q:ℤ)≤cutoff q*2^s) : stepCost q j s a ≤ perLevel q := by
  let K:=cutoff q
  let d:=(2:ℕ)^s
  let H:=uniformWidth q
  let X:=comparisonWidth q
  let y:=(binaryEval (quotient (degree (normBound q)+1) (normBound q)
    (binaryEval (ratio a d)).val)).val
  obtain ⟨ha,hd,hK⟩:=state_words q s a hs fits
  have two : bounded (2:ℚ) H := tiny q 2 (by decide)
  have rat : boundedLeaves H (ratio a d) := ⟨ha,hd⟩
  have c₁:=(small_cost q _ rat (by change 3≤9;decide)).1
  have c₂:=(small_cost q (twice d) ⟨two,hd⟩ (by change 3≤9;decide)).1
  have c₃:=(small_cost q (move true a K) ⟨⟨two,ha⟩,hK⟩ (by change 5≤9;decide)).1
  have c₄:=(small_cost q (move false a K) ⟨⟨two,ha⟩,hK⟩ (by change 5≤9;decide)).1
  have c₅:=(small_cost q _ (endpoint_safe q j 3 hj (by decide)) (by rfl)).1
  have c₆:=(small_cost q _ (endpoint_safe q j 5 hj (by decide)) (by rfl)).1
  have c₇:=BitArithmetic.less_cost X y (binaryEval (endpoint q j 3)).val
  have c₈:=BitArithmetic.less_cost X (binaryEval (endpoint q j 5)).val y
  have ar : bounded (binaryEval (ratio a d)).val (H+H) := by
    rw [(binaryEval_spec _).1]
    exact divide ha hd
  have c₉ := (quotient_bit_evaluation (degree (normBound q)) (normBound q) (H+H)
    (binaryEval (ratio a d)).val ar).2
  change _ ≤ tick X at c₇ c₈
  change _ ≤ nodeLimit q*tick (nodeLimit q*(leafLimit q+1)+1) at c₉
  change (binaryEval (ratio a d)).cost + (binaryEval (twice d)).cost +
    (binaryEval (move true a K)).cost + (binaryEval (move false a K)).cost +
    (binaryEval (endpoint q j 3)).cost + (binaryEval (endpoint q j 5)).cost +
    (BitArithmetic.less X y (binaryEval (endpoint q j 3)).val).cost +
    (BitArithmetic.less X (binaryEval (endpoint q j 5)).val y).cost + _ ≤ _
  dsimp only [perLevel]
  dsimp only [d,X] at c₁ c₂ c₇ c₈ c₉ ⊢
  omega

theorem step_correct (q j s : ℕ) (a : ℤ) (hj : j<q) (hs : s≤depth q)
    (fits : |a|+(cutoff q:ℤ)≤cutoff q*2^s) :
    let r := (binaryEval (ratio a ((2:ℕ)^s))).val
    let y := (binaryEval (quotient (degree (normBound q)+1) (normBound q) r)).val
    r = Dyadic.value ⟨a,s⟩ ∧ y=evaluator q r ∧
      branch q j y = (if |y-target q j|≤1/(8*(q:ℚ)) then none else some (decide (y<target q j))) := by
  dsimp only
  obtain ⟨ha,hd,_⟩ := state_words q s a hs fits
  let r:=(binaryEval (ratio a ((2:ℕ)^s))).val
  have ar : bounded r (uniformWidth q+uniformWidth q) := by
    dsimp [r]
    rw [(binaryEval_spec _).1]
    exact divide ha hd
  have value : (binaryEval (quotient (degree (normBound q)+1) (normBound q) r)).val=evaluator q r :=
    (quotient_bit_evaluation _ _ _ _ ar).1
  refine ⟨?_,value,?_⟩
  · rw [(binaryEval_spec _).1,(words a _ (cutoff q)).1]
    simp [Dyadic.value]
  · change branch q j (binaryEval (quotient _ _ r)).val=_
    apply branch_correct _ _ hj
    rw [value]
    exact cdf_height q r ar

private def treeCost (charge : ℕ→ℤ→ℕ) (test : ℕ→ℤ→Option Bool)
    (K s : ℕ) (a : ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => charge s a + match test s a with
    | none => 0
    | some true => treeCost charge test K (s+1) (2*a+K) n
    | some false => treeCost charge test K (s+1) (2*a-K) n

private theorem tree_bound (charge : ℕ→ℤ→ℕ) (test : ℕ→ℤ→Option Bool)
    (K L C s : ℕ) (a : ℤ) (n : ℕ) (hs : s+n≤L)
    (price : ∀ s a, s≤L → |a|+(K:ℤ)≤K*2^s → charge s a≤C)
    (fits : |a|+(K:ℤ)≤K*2^s) : treeCost charge test K s a n ≤ n*C := by
  induction n generalizing s a with
  | zero => simp only [treeCost,Nat.zero_mul,le_refl]
  | succ n ih =>
    have parent:=price s a (by omega) fits
    have aux (b : ℤ) (ab : |b|≤2*|a|+K) :
        treeCost charge test K (s+1) b n≤n*C := by
      apply ih _ _ (by omega)
      rw [pow_succ]
      linarith
    rw [treeCost,Nat.succ_mul,Nat.add_comm (n*C)]
    apply Nat.add_le_add parent
    split
    · exact Nat.zero_le _
    · have z:=abs_add_le (2*a) (K:ℤ)
      rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2),abs_of_nonneg (Int.natCast_nonneg _)] at z
      exact aux _ z
    · have z:=abs_sub (2*a) (K:ℤ)
      rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2),abs_of_nonneg (Int.natCast_nonneg _)] at z
      exact aux _ z

def searchCost (q j s : ℕ) (a : ℤ) (n : ℕ) : ℕ :=
  treeCost (stepCost q j) (fun t v=>branch q j (evaluator q (Dyadic.value ⟨v,t⟩))) (cutoff q) s a n

theorem representative_arithmetic_cost (q : ℕ) (j : Fin q) :
    searchCost q j 0 0 (depth q) ≤ depth q*perLevel q :=
  tree_bound _ _ _ (depth q) _ 0 0 (depth q) (by omega)
    (fun s a hs h=>stepCost_bound q j s a j.isLt hs h) (by simp)

end MostLikelyDelaunay.TaylorCost
