-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.BitArithmeticSigned
import MostLikelyDelaunay.RationalClearance

namespace MostLikelyDelaunay.BitArithmetic

open BitArithmeticWords BitArithmeticGCD BitArithmeticSigned RationalClearance

def opBudget (B : ℕ) : ℕ := 1000000*(B+2)^4

def workWidth (B : ℕ) : ℕ := 2*B+4

theorem work_capacity (B : ℕ) : 2*(2^B*2^B) < 2^(workWidth B) := by
  rw [workWidth,show 2*B+4=B+B+4 by omega,pow_add,pow_add]
  have h : 0<(2:ℕ)^B := pow_pos (by decide) _
  nlinarith only [Nat.mul_pos h h]

private theorem single_capacity (B : ℕ) : 2^B < 2^(workWidth B) := by
  have : 0<(2:ℕ)^B := pow_pos (by decide) _
  have h := work_capacity B
  nlinarith only [h,Nat.mul_le_mul_left (2^B) (show 1≤2^B by omega)]

def repr (q : ℚ) := (q.num,q.den)

inductive Op where | add | sub | mul | div
  deriving DecidableEq, Repr

def value : Op → ℚ → ℚ → ℚ
  | .add,x,y => x+y
  | .sub,x,y => x-y
  | .mul,x,y => x*y
  | .div,x,y => x/y

private def pre : Op → ℚ → ℚ
  | .sub,y => -y
  | .div,y => y⁻¹
  | _,y => y

def prepare : Op → ℤ × ℕ → ℤ × ℕ
  | .sub,(n,d) => (-n,d)
  | .div,(n,d) => if n=0 then (0,1) else (signed (decide (n<0)) d,n.natAbs)
  | _,q => q

theorem prepare_exact (op : Op) (y : ℚ) :
    prepare op (repr y)=repr (pre op y) := by
  cases op with
  | add | mul => rfl
  | sub => simp [prepare,pre,repr]
  | div =>
    rcases lt_trichotomy y.num 0 with h | h | h
    · simp [prepare,repr,pre,h,h.ne,signed,Int.sign_eq_neg_one_of_neg h]
    · simp [prepare,repr,pre,h]
    · simp [prepare,repr,pre,h.ne',not_lt.mpr h.le,signed,Int.sign_eq_one_of_pos h]

private theorem pre_height (op : Op) (y : ℚ) (B : ℕ) (hy : height y ≤ 2^B) :
    height (pre op y) ≤ 2^B := by
  have hn := (le_max_left y.num.natAbs y.den).trans hy
  have hd := (le_max_right y.num.natAbs y.den).trans hy
  have one : 1≤(2:ℕ)^B := Nat.one_le_two_pow
  change max (repr (pre op y)).1.natAbs (repr (pre op y)).2 ≤ _
  rw [←prepare_exact]
  cases op with
  | add | mul => exact hy
  | sub => simpa [prepare,repr,height] using hy
  | div =>
    by_cases z : y.num=0
    · simp [prepare,repr,z,one]
    · by_cases neg : y.num<0 <;> simp [prepare,repr,z,neg,signed,hd,hn]

def core (product : Bool) (w : ℕ) (x y : ℤ × ℕ) : Meter (ℤ × ℕ) :=
  let d := multiply w x.2 w y.2
  if product then
    let n := times w x.1 y.1
    let q := normalize w n.val d.val
    ⟨q.val,d.cost+n.cost+q.cost+10*w+20⟩
  else
    let a := times w x.1 y.2
    let b := times w y.1 x.2
    let n := plus w a.val b.val
    let q := normalize w n.val d.val
    ⟨q.val,d.cost+a.cost+b.cost+n.cost+q.cost+10*w+20⟩

theorem core_exact (prod : Bool) (B : ℕ) (x y : ℚ)
    (hx : height x ≤ 2^B) (hy : height y ≤ 2^B) :
    (core prod (workWidth B) (repr x) (repr y)).val=repr (if prod then x*y else x+y) := by
  let w := workWidth B
  let h := (2:ℕ)^B
  have xs : x.num.natAbs≤h := (le_max_left ..).trans hx
  have xd : x.den≤h := (le_max_right ..).trans hx
  have ys : y.num.natAbs≤h := (le_max_left ..).trans hy
  have yd : y.den≤h := (le_max_right ..).trans hy
  have wide : 2*(h*h)<2^w := work_capacity B
  have single : h<2^w := single_capacity B
  have bound {a b : ℕ} (ha : a≤h) (hb : b≤h) : a*b<2^w :=
    (Nat.mul_le_mul ha hb).trans_lt (by omega)
  have d := multiply_exact w x.den w y.den (yd.trans_lt single) (bound xd yd)
  have m := times_exact w x.num y.num (ys.trans_lt single) (bound xs ys)
  have a := times_exact w x.num (y.den:ℤ) (by simpa using yd.trans_lt single) (by simpa using bound xs yd)
  have b := times_exact w y.num (x.den:ℤ) (by simpa using xd.trans_lt single) (by simpa using bound ys xd)
  have mag : (x.num*(y.den:ℤ)).natAbs+(y.num*(x.den:ℤ)).natAbs<2^w := by
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    have a' := Nat.mul_le_mul xs yd
    have b' := Nat.mul_le_mul ys xd
    omega
  cases prod with
  | true =>
    simp only [core,repr,↓reduceIte]
    change (normalize w (times w x.num y.num).val (multiply w x.den w y.den).val).val=repr (x*y)
    rw [m,d,normalize_exact _ _ _ (by simpa only [Int.natAbs_mul] using bound xs ys) (bound xd yd),Rat.mul_def']
    rfl
  | false =>
    simp only [core,repr,Bool.false_eq_true,↓reduceIte]
    change (normalize w (plus w (times w x.num y.den).val (times w y.num x.den).val).val
      (multiply w x.den w y.den).val).val=repr (x+y)
    rw [a,b,d,plus_exact _ _ _ mag,normalize_exact _ _ _
      ((Int.natAbs_add_le ..).trans_lt mag) (bound xd yd),Rat.add_def']
    rfl

def isProduct : Op → Bool
  | .mul | .div => true
  | _ => false

def run (op : Op) (B : ℕ) (x y : ℚ) : Meter (ℤ × ℕ) :=
  let w := workWidth B
  let r := core (isProduct op) w (repr x) (prepare op (repr y))
  ⟨r.val,r.cost+8*w+12⟩

theorem run_exact (op : Op) (B : ℕ) (x y : ℚ) (hx : height x ≤ 2^B) (hy : height y ≤ 2^B) :
    (run op B x y).val=repr (value op x y) := by
  simp only [run,prepare_exact,core_exact _ _ _ _ hx (pre_height op y B hy)]
  cases op <;> simp [pre,isProduct,value,div_eq_mul_inv,sub_eq_add_neg]

private theorem core_cost (prod : Bool) (w : ℕ) (x y : ℤ × ℕ) :
    (core prod w x y).cost ≤ 200*(w+2)^3+3*((30*w+10)*w+3*w+10)+88*w+39 := by
  have hp := normalize_cost w (plus w (times w x.1 y.2).val (times w y.1 x.2).val).val (multiply w x.2 w y.2).val
  have hm := normalize_cost w (times w x.1 y.1).val (multiply w x.2 w y.2).val
  cases prod
  all_goals simp only [core,Bool.false_eq_true,↓reduceIte,multiply_cost,times_cost,plus_cost]
  all_goals nlinarith only [hp,hm,Nat.zero_le w,Nat.zero_le (w*w)]

theorem run_cost (op : Op) (B : ℕ) (x y : ℚ) : (run op B x y).cost+8*(workWidth B)+20 ≤ opBudget B := by
  have h := core_cost (isProduct op) (workWidth B) (repr x) (prepare op (repr y))
  simp only [run,workWidth,opBudget] at h ⊢
  nlinarith only [h,Nat.zero_le B,Nat.zero_le (B*B),Nat.zero_le (B*B*B),Nat.zero_le (B*B*B*B)]

def less (B : ℕ) (x y : ℚ) : Meter Bool :=
  let r := run .sub B x y
  ⟨decide (r.val.1<0),r.cost+8*workWidth B+20⟩

theorem less_exact (B : ℕ) (x y : ℚ) (hx : height x ≤ 2^B) (hy : height y ≤ 2^B) :
    (less B x y).val=decide (x<y) := by
  rw [less,run_exact _ _ _ _ hx hy]
  change decide ((x-y).num<0) = decide (x<y)
  have h : (x-y).num<0 ↔ x<y := by rw [←not_le,Rat.num_nonneg,not_le,sub_neg]
  simp only [h]

theorem less_cost (B : ℕ) (x y : ℚ) : (less B x y).cost≤opBudget B := run_cost .sub B x y

def equal (B : ℕ) (x y : ℚ) : Meter Bool :=
  let r := run .sub B x y
  ⟨decide (r.val.1=0),r.cost+8*workWidth B+20⟩

theorem equal_exact (B : ℕ) (x y : ℚ) (hx : height x ≤ 2^B) (hy : height y ≤ 2^B) :
    (equal B x y).val=decide (x=y) := by
  rw [equal,run_exact _ _ _ _ hx hy]
  simp [value,repr,sub_eq_zero]

theorem equal_cost (B : ℕ) (x y : ℚ) : (equal B x y).cost≤opBudget B := run_cost .sub B x y

end MostLikelyDelaunay.BitArithmetic
