-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ParamArithmetic

namespace MostLikelyDelaunay.ParamCutoff
open FaceCost FaceCost.Code ParamArithmetic
open scoped ParamArithmetic
open BitArithmeticWords
variable {X : Type} [Width X]

def cmp : Code (ℕ×ℕ) Bool := primitive (fun ab=>decide (ab.1≤ab.2)) 1 (by
  intro ⟨a,b⟩;change 1≤1*((a+1+(b+1)+1)+1);omega)

def testLE (x y : Code X ℕ) := compose cmp (pair x y)

def scan (test : Code (X×ℕ) Bool) (x : X) : ℕ→Meter ℕ
  | 0=>⟨0,1⟩
  | n+1=>
    let tail:=scan test x n
    let v:=test.val (x,n)
    ⟨if v then tail.val else n+1,tail.cost+test.cost (x,n)+width (x,n)+3⟩

theorem scan_result (test : Code (X×ℕ) Bool) (x : X) (key : ℕ)
    (ht : ∀ j, test.val (x,j)=true ↔ key≤j) (n : ℕ) :
    (scan test x n).val=min n key := by
  induction n with
  | zero=>simp [scan]
  | succ n ih=>
    change (if test.val (x,n) then (scan test x n).val else n+1)=_
    rw [ih];split
    · next h=>have := (ht n).1 h;omega
    · next h=>have := mt (ht n).2 h;omega

private theorem scan_work (test : Code (X×ℕ) Bool) (x : X) (k n : ℕ) (hn : n≤k) :
    (scan test x n).val≤n ∧ (scan test x n).cost≤1+n*(test.cap.atN (width (x,k))+width (x,k)+3) := by
  induction n with
  | zero=>simp [scan]
  | succ n ih=>
    have h := ih (by omega)
    have rank : width (x,n)≤width (x,k) := by change width x+(n+1)+1≤width x+(k+1)+1;omega
    have cv := (test.valid (x,n)).trans (test.cap.monotone rank)
    constructor
    · change (if test.val (x,n) then (scan test x n).val else n+1)≤n+1;split <;> omega
    · change (scan test x n).cost+test.cost (x,n)+width (x,n)+3 ≤ _
      rw [Nat.succ_mul];omega

def search (test : Code (X×ℕ) Bool) : Code (X×ℕ) ℕ where
  val x:=(scan test x.1 x.2).val
  cost x:=(scan test x.1 x.2).cost
  cap:=.plus (.plus .var (.k 2)) (.times .var (.plus (.plus test.cap .var) (.k 3)))
  valid p:=by
    obtain ⟨v,c⟩:=scan_work test p.1 p.2 p.2 le_rfl
    change (scan test p.1 p.2).cost≤1+p.2*(test.cap.atN (width p)+width p+3) at c
    have h : p.2≤width p := by change p.2≤width p.1+(p.2+1)+1;omega
    have := Nat.mul_le_mul_right (test.cap.atN (width p)+width p+3) h
    change (scan test p.1 p.2).val+1+(scan test p.1 p.2).cost≤width p+2+width p*(test.cap.atN (width p)+width p+3)
    omega

def code (lo A p q : ℕ) : Code (ℕ×ℕ) ℕ :=
  let lhs := powN (mulN (constC A) sndC) q
  let rhs := powN (fstC : Code (ℕ×ℕ) ℕ) q
  let test := boolAnd (testLE (constC lo) sndC) (testLE (compose lhs fstC) (mulN (compose rhs fstC) (powN sndC p)))
  compose (search test) (pair idC (addN (constC lo) lhs))

theorem computes (lo A p q u v key : ℕ) (hp : 0<p) (hu : 0<u)
    (spec : ∀ j,key≤j ↔ lo≤j ∧ (A*v)^q ≤ u^q*j^p) :
    (code lo A p q).val (u,v)=key := by
  let L:=(A*v)^q
  let x:=(u,v)
  let T : Code ((ℕ×ℕ)×ℕ) Bool :=
    boolAnd (testLE (constC lo) sndC)
      (testLE (compose (powN (mulN (constC A) sndC) q) fstC)
        (mulN (compose (powN (fstC : Code (ℕ×ℕ) ℕ) q) fstC) (powN sndC p)))
  have e : ∀ j,T.val (x,j)=true ↔ key≤j := by
    intro j
    change (decide (lo≤j) && decide (((powN (mulN (constC A) sndC) q).val (u,v)) ≤
      (powN (fstC : Code (ℕ×ℕ) ℕ) q).val (u,v) * (powN (sndC : Code ((ℕ×ℕ)×ℕ) ℕ) p).val (x,j))) = true ↔ _
    simp only [powN_val,Bool.and_eq_true,decide_eq_true_eq];exact (spec j).symm
  have hi : key≤lo+L := (spec _).2 ⟨by omega,by
    by_cases z : lo+L=0
    · have zl : L=0 := by omega
      exact zl.trans_le (Nat.zero_le _)
    · have large:=le_self_pow₀ (by omega : 1≤lo+L) hp.ne'
      exact ((Nat.le_add_left L lo).trans large).trans (Nat.le_mul_of_pos_left _ (pow_pos hu _))⟩
  change (scan T x (lo+(powN (mulN (constC A) sndC) q).val x)).val=_
  rw [powN_val];exact (scan_result T x key e (lo+L)).trans (min_eq_right hi)

theorem first3 (A p q u v : ℕ) (hp : 0<p) (hq : 0<q) (hu : 0<u) (hv : 0<v) :
    (code 3 A p q).val (u,v) = TailScales.cutoff A ((p:ℝ)/q) ((u:ℝ)/v) := by
  apply computes _ _ _ _ _ _ _ hp hu
  intro j
  rw [TailScales.cutoff_le_iff A (by positivity) (by positivity)]
  by_cases ge:3≤j
  · rw [and_iff_right ge,and_iff_right ge,TailScales.integer_test A j p q u v (by omega) hq hv]
  · simp [ge]

theorem first1 (A p q u v : ℕ) (hp : 0<p) (hq : 0<q) (hu : 0<u) (hv : 0<v) :
    (code 1 A p q).val (u,v) = GeometricPrecision.first A ((p:ℝ)/q) ((u:ℝ)/v) := by
  apply computes _ _ _ _ _ _ _ hp hu
  intro j
  rw [GeometricPrecision.first_le_iff (Nat.cast_nonneg A) (by positivity) (by positivity)]
  by_cases ge:1≤j
  · rw [and_iff_right ge,and_iff_right ge,TailScales.integer_test A j p q u v ge hq hv]
  · simp [ge]

end MostLikelyDelaunay.ParamCutoff
