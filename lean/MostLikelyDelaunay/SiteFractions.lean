-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.BinaryMul

namespace MostLikelyDelaunay.SiteFractions
open LayoutCode BinaryOps

abbrev Signed := N × N
abbrev Frac := Signed × N
abbrev XY := Frac × Frac

def val (f : Frac) : ℚ := ((f.1.1.n:ℚ) - f.1.2.n) / f.2.n
def proper (f : Frac) : Prop := f.2.n ≠ 0
def xy (p : XY) : GridCurves.Point := (val p.1,val p.2)
def good (p : XY) := proper p.1 ∧ proper p.2
def whole (x y : ℕ) : Frac := ((⟨x⟩,⟨y⟩),⟨1⟩)

structure Arithmetic where
  times : Op (N×N) N
  correct : ∀ a b : N,(times.val (a,b)).n=a.n*b.n

def native : Arithmetic := ⟨BinaryMul.product, fun _ _ => rfl⟩

variable {T : Type} [Rep T]

def anum (x y : Op T N) := (x.pair y).comp plus
def mnum (M : Arithmetic) (x y : Op T N) := (x.pair y).comp M.times

def negF (x : Op T Frac) : Op T Frac := (x.L.R.pair x.L.L).pair x.R
def addF (M : Arithmetic) (x y : Op T Frac) : Op T Frac :=
  let pos := anum (mnum M x.L.L y.R) (mnum M y.L.L x.R)
  let neg := anum (mnum M x.L.R y.R) (mnum M y.L.R x.R)
  (pos.pair neg).pair (mnum M x.R y.R)

def mulF (M : Arithmetic) (x y : Op T Frac) : Op T Frac :=
  let pos := anum (mnum M x.L.L y.L.L) (mnum M x.L.R y.L.R)
  let neg := anum (mnum M x.L.L y.L.R) (mnum M x.L.R y.L.L)
  (pos.pair neg).pair (mnum M x.R y.R)

def eqF (M : Arithmetic) (x y : Op T Frac) : Op T Bool :=
  let l := anum (mnum M x.L.L y.R) (mnum M y.L.R x.R)
  let r := anum (mnum M x.L.R y.R) (mnum M y.L.L x.R)
  Op.test injectN l r (konst true) (konst false)

@[simp] theorem whole_val (x y) : val (whole x y) = (x:ℚ)-y := by simp [whole,val]
@[simp] theorem whole_ok (x y) : proper (whole x y) := by exact Nat.one_ne_zero

@[simp] theorem neg_val (x : Op T Frac) (a : T) : val ((negF x).val a) = -val (x.val a) := by
  simp only [negF,Op.pair,Op.comp,fst,snd,val]; ring
@[simp] theorem neg_ok (x : Op T Frac) (a : T) : proper ((negF x).val a) ↔ proper (x.val a) := Iff.rfl

@[simp] theorem add_ok (M : Arithmetic) (x y : Op T Frac) (a : T) :
    proper ((addF M x y).val a) ↔ proper (x.val a) ∧ proper (y.val a) := by
  simp [proper,addF,mnum,Op.comp,Op.pair,fst,snd,M.correct]
@[simp] theorem mul_ok (M : Arithmetic) (x y : Op T Frac) (a : T) :
    proper ((mulF M x y).val a) ↔ proper (x.val a) ∧ proper (y.val a) := by
  simp [proper,mulF,mnum,Op.comp,Op.pair,fst,snd,M.correct]

theorem add_val (M : Arithmetic) (x y : Op T Frac) (a : T) (hx : proper (x.val a)) (hy : proper (y.val a)) :
    val ((addF M x y).val a) = val (x.val a)+val (y.val a) := by
  have dx : ((x.val a).2.n:ℚ) ≠ 0 := by exact_mod_cast hx
  have dy : ((y.val a).2.n:ℚ) ≠ 0 := by exact_mod_cast hy
  simp only [addF,val,mnum,anum,Op.comp,Op.pair,fst,snd,plus,M.correct,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

theorem mul_val (M : Arithmetic) (x y : Op T Frac) (a : T) :
    val ((mulF M x y).val a) = val (x.val a)*val (y.val a) := by
  simp only [mulF,val,mnum,anum,Op.comp,Op.pair,fst,snd,plus,M.correct,Nat.cast_add,Nat.cast_mul]
  rw [div_mul_div_comm]
  congr 1
  ring

theorem eq_val (M : Arithmetic) (x y : Op T Frac) (a : T) (hx : proper (x.val a)) (hy : proper (y.val a)) :
    (eqF M x y).val a = decide (val (x.val a)=val (y.val a)) := by
  have dx : ((x.val a).2.n:ℚ) ≠ 0 := by exact_mod_cast hx
  have dy : ((y.val a).2.n:ℚ) ≠ 0 := by exact_mod_cast hy
  have n_eq (u v : N) : u=v ↔ u.n=v.n := by cases u;cases v;simp
  simp only [eqF,Op.test,konst,n_eq,mnum,anum,Op.comp,Op.pair,fst,snd,plus,M.correct,val,
    div_eq_div_iff dx dy]
  split
  · rename_i h
    have h' := congrArg (fun n : ℕ=>(n:ℚ)) h
    push_cast at h'
    symm
    apply decide_eq_true
    linarith
  · rename_i h
    symm
    apply decide_eq_false
    intro e
    apply h
    exact_mod_cast (show ((x.val a).1.1.n:ℚ)*(y.val a).2.n+(y.val a).1.2.n*(x.val a).2.n =
      ((x.val a).1.2.n:ℚ)*(y.val a).2.n+(y.val a).1.1.n*(x.val a).2.n by linarith)

end MostLikelyDelaunay.SiteFractions
