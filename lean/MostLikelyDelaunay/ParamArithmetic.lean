-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.SingleSchedule
import MostLikelyDelaunay.BitArithmeticFace

namespace MostLikelyDelaunay.ParamArithmetic
open FaceCost FaceCost.Code RationalClearance RationalClearanceBits

scoped instance counterWidth : Width ℕ := ⟨fun n => n+1⟩
open scoped ParamArithmetic

def plus : Code (ℕ×ℕ) ℕ := primitive (fun p => p.1+p.2) 1 (by
  intro ⟨a,b⟩;change a+b+1≤1*((a+1+(b+1)+1)+1);omega)

def product : Code (ℕ×ℕ) ℕ where
  val p:=p.1*p.2
  cost p:=arithP.atN (width p)
  cap:=.plus (powP (.plus .var (.k 1)) 2) arithP
  valid p:=by
    apply Nat.add_le_add_right
    change p.1*p.2+1 ≤ (powP (.plus .var (.k 1)) 2).atN _
    rw [powP_at];change _≤(p.1+1+(p.2+1)+1+1)^2
    nlinarith only [Nat.zero_le (p.1^2),Nat.zero_le (p.2^2),Nat.zero_le (p.1*p.2)]

variable {X : Type} [Width X]

def addN (x y : Code X ℕ) := compose plus (pair x y)
def mulN (x y : Code X ℕ) := compose product (pair x y)
def powN (x : Code X ℕ) : ℕ→Code X ℕ
  | 0=>constC 1
  | k+1=>mulN (powN x k) x

@[simp] theorem powN_val (x : Code X ℕ) (k : ℕ) (i : X) : (powN x k).val i=(x.val i)^k := by
  induction k with
  | zero=>simp [powN,constC]
  | succ k ih=>change (powN x k).val i*x.val i=_;rw [ih,pow_succ]

theorem rounded_bound (m : ℕ) : 2^Nat.clog 2 (m+1)≤2*(m+1) := by
  generalize h : Nat.clog 2 (m+1) = n
  cases n with
  | zero=>simp;omega
  | succ n=>
    have z : n<Nat.clog 2 (m+1) := by omega
    have := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).1 z
    rw [pow_succ];omega

def doubleUntil (m : ℕ) : ℕ→ℕ→BitArithmeticWords.Meter ℕ
  | 0,a=>⟨a,a+m+2⟩
  | k+1,a=>if m+1≤a then ⟨a,a+m+2⟩ else
    let y:=doubleUntil m k (a+a)
    ⟨y.val,y.cost+4*(a+m+2)⟩

private theorem double_exact (m i t : ℕ) (h : i≤Nat.clog 2 (m+1)) (fuel : Nat.clog 2 (m+1) ≤ i+t) :
    (doubleUntil m t (2^i)).val=2^Nat.clog 2 (m+1) ∧
    (doubleUntil m t (2^i)).cost≤(t+1)*(12*(m+2)) := by
  have size : 2^i≤2*(m+1) := (Nat.pow_le_pow_right (by decide) h).trans (rounded_bound m)
  induction t generalizing i with
  | zero=>
    have eq:i=Nat.clog 2 (m+1):=by omega
    constructor
    · rw [eq];rfl
    · change 2^i+m+2≤_;omega
  | succ t ih=>
    rw [doubleUntil]
    split
    · next pass=>
      have le:Nat.clog 2 (m+1) ≤ i := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 pass
      rw [show i=Nat.clog 2 (m+1) by omega]
      refine ⟨rfl,?_⟩
      have hh:=rounded_bound m
      change 2^Nat.clog 2 (m+1)+m+2 ≤ (t+1+1)*(12*(m+2));rw [Nat.succ_mul];omega
    · next fail=>
      have less:= (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).2 (Nat.lt_of_not_ge fail)
      have hn : i+1≤Nat.clog 2 (m+1) := less
      have nextSize : 2^(i+1)≤2*(m+1) := (Nat.pow_le_pow_right (by decide) hn).trans (rounded_bound m)
      have recStep :=ih (i+1) hn (by omega) nextSize
      rw [show 2^i+2^i=2^(i+1) by rw [pow_succ];omega]
      refine ⟨recStep.1,?_⟩
      change (doubleUntil m t (2^(i+1))).cost+4*(2^i+m+2)≤_
      rw [Nat.succ_mul (t+1)];have hh:=recStep.2;omega

def roundPow : Code ℕ ℕ where
  val m:=(doubleUntil m (m+1) 1).val
  cost m:=(doubleUntil m (m+1) 1).cost
  cap:=.times (.k 30) (powP (.plus .var (.k 1)) 2)
  valid m:=by
    have f:=double_exact m 0 (m+1) (Nat.zero_le _) (by simpa using (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (Nat.lt_two_pow_self.le : m+1 ≤ 2^(m+1)))
    simp only [pow_zero] at f
    rw [P.atN,powP_at]
    change (doubleUntil m (m+1) 1).val+1+(doubleUntil m (m+1) 1).cost≤30*(m+1+1)^2
    rw [f.1]
    have := rounded_bound m
    nlinarith only [this,f.2,Nat.zero_le m,Nat.zero_le (m*m)]

@[simp] theorem roundPow_val (m : ℕ) : roundPow.val m=2^Nat.clog 2 (m+1) := by
  exact (double_exact m 0 (m+1) (Nat.zero_le _) (by simpa using (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (Nat.lt_two_pow_self.le : m+1 ≤ 2^(m+1)))).1

def natRat : Code ℕ ℚ := primitive (fun n : ℕ => (n:ℚ)) 2 (by
  intro n
  have rat : bounded (n:ℚ) (n+1) := by
    change max _ _ ≤ 2^(n+1)
    simp only [Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
    exact max_le (Nat.le_trans (Nat.le_succ _) (Nat.lt_two_pow_self).le) (Nat.one_le_two_pow)
  have := widthBound rat
  change _≤2*((n+1)+1);omega)

def divideN (k : ℚ) (u : Code X ℕ) := divQ (constC k) (compose natRat u)

end MostLikelyDelaunay.ParamArithmetic
