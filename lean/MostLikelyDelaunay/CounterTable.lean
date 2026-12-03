-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GeometryMarkedBits
import MostLikelyDelaunay.CatalogueLists
import MostLikelyDelaunay.BitArithmeticFace

namespace MostLikelyDelaunay.CounterTable
open FaceCost FaceCost.Code BitArithmeticWords RationalClearanceBits Enumerated

scoped instance counters : Width ℕ := ⟨fun n=>n+1⟩

private theorem pow_width (q : ℚ) (n : ℕ) : width (q^n) ≤ n*width q+1 := by
  apply widthBound
  induction n with
  | zero => simpa only [pow_zero,Nat.zero_mul] using (show bounded 1 0 by unfold bounded; decide)
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact times_bound ih (ratBound q)

def powerLoop (q : ℚ) : ℕ → Meter ℚ
  | 0 => ⟨1,2⟩
  | n+1 =>
    let r:=powerLoop q n
    ⟨mulOp.val (r.val,q),r.cost+mulOp.cost (r.val,q)+n+3⟩

theorem power_value (q : ℚ) (n : ℕ) : (powerLoop q n).val=q^n := by
  induction n with
  | zero => simp [powerLoop]
  | succ n ih => change (powerLoop q n).val*q=q^(n+1);rw [ih,pow_succ]

private def word (q : ℚ) : P := .plus (.times .var (.k (width q))) (.k (width q+2))

private theorem power_time (q : ℚ) (N n : ℕ) (h : n≤N) :
    (powerLoop q n).cost ≤ n*(arithP.atN ((word q).atN N)+N+3)+2 := by
  induction n with
  | zero => simp [powerLoop]
  | succ n ih =>
    have small : n≤N := by omega
    have inputW : width (q^n,q) ≤ (word q).atN N := by
      change width (q^n)+width q+1≤N*width q+(width q+2)
      have h1:=pow_width q n
      have h2:=Nat.mul_le_mul_right (width q) small
      omega
    have op := arithP.monotone inputW
    have prior:=ih small
    change (powerLoop q n).cost+arithP.atN (width ((powerLoop q n).val,q))+n+3≤_
    rw [power_value,Nat.succ_mul]
    omega

def powerC (q : ℚ) : Code ℕ ℚ where
  val n:=(powerLoop q n).val
  cost n:=(powerLoop q n).cost
  cap:=.plus (.plus (.times .var (.k (width q))) (.k 3))
    (.times .var (.plus (.plus (.comp arithP (word q)) .var) (.k 3)))
  valid n:=by
    let p : P:=.plus (.plus (.times .var (.k (width q))) (.k 3))
      (.times .var (.plus (.plus (.comp arithP (word q)) .var) (.k 3)))
    apply le_trans _ (p.monotone (show n≤width n by change n≤n+1;omega))
    change width (powerLoop q n).val+(powerLoop q n).cost≤n*width q+3+n*(arithP.atN ((word q).atN n)+n+3)
    rw [power_value]
    have a:=pow_width q n
    have b:=power_time q n n (le_refl n)
    omega

def rangeC : Code ℕ (List ℕ) where
  val:=List.range
  cost n:=(n+1)*(n+3)
  cap:=.plus (.times (.plus .var (.k 1)) (.plus .var (.k 3)))
    (.plus (.times .var (.plus .var (.k 2))) (.k 1))
  valid n:=by
    have w:=listWidth_bound (List.range n) (n+1) (fun x hx=>show x+1≤n+1 from Nat.add_le_add_right (List.mem_range.mp hx).le _)
    rw [List.length_range] at w
    change width (List.range n)≤n*(n+2)+1 at w
    have h: width (List.range n)+(n+1)*(n+3)≤(n+1)*(n+3)+(n*(n+2)+1) := by omega
    exact h.trans ((P.plus (.times (.plus .var (.k 1)) (.plus .var (.k 3)))
      (.plus (.times .var (.plus .var (.k 2))) (.k 1))).monotone (show n≤width n by change n≤n+1;omega))

private def affine (a b : ℕ) : Code ℕ ℕ where
  val n:=a*n+b
  cost n:=(a+b+2)*(n+1)+2
  cap:=.plus (.times (.k (2*a+b+2)) .var) (.k (b+3))
  valid n:=by
    change a*n+b+1+((a+b+2)*(n+1)+2)≤(2*a+b+2)*(n+1)+(b+3)
    ring_nf;omega

private def sumC : Code (ℕ×ℕ) ℕ :=
  ⟨fun p=>p.1+p.2,fun p=>2*width p+1,.plus (.times (.k 3) .var) (.k 1),fun ⟨a,b⟩=>by
    change a+b+1+(2*(a+1+(b+1)+1)+1)≤3*(a+1+(b+1)+1)+1;omega⟩

private def depth : Code Entry ℕ := compose sumC (pair (compose (affine 2 0) fstC) (left sndC))

def fieldC : Code Entry ℚ := mul (compose (powerC (1/2)) depth) (compose (powerC (5/4)) (right sndC))
def scaleC := powerC (1/2)

theorem field_value (e : Entry) :
    fieldC.val e=FieldGrid.field (FieldGrid.dyadicStart (2*e.1+e.2.1)) e.2.2 := by
  change (powerLoop (1/2) _).val*(powerLoop (5/4) _).val=_
  rw [power_value,power_value];rfl

private def previous : Code Entry Entry := pair fstC (pair (left sndC)
  (compose (⟨fun n=>n-1,width,.times (.k 2) .var,fun n=>by change n-1+1+(n+1)≤2*(n+1);omega⟩ : Code ℕ ℕ)
    (right sndC)))

private def allow : Code Entry Bool :=
  let indices : Code Entry Bool := ⟨fun e=>decide (3≤e.1 ∧ e.1≤e.2.1 ∧ e.2.2≤4*(2*e.1+e.2.1)),
    fun e=>24*(width e+1),.plus (.times (.k 24) (.plus .var (.k 1))) (.k 1),fun e=>by change 1+24*(width e+1)≤24*(width e+1)+1;omega⟩
  let first : Code Entry Bool := ⟨fun e=>decide (e.2.2=0),width,.plus .var (.k 1),fun e=>by change 1+width e≤width e+1;omega⟩
  boolAnd indices (ifC first (constC true) (ltQ (compose fieldC previous) (constC (1/4))))

private theorem allow_value (e : Entry) : allow.val e=decide
    (3≤e.1 ∧ e.1≤e.2.1 ∧ e.2.2≤4*(2*e.1+e.2.1) ∧
    (e.2.2=0 ∨ FieldGrid.field (FieldGrid.dyadicStart (2*e.1+e.2.1)) (e.2.2-1)<1/4)) := by
  change (decide _ && (if decide (e.2.2=0) then true else decide (fieldC.val (previous.val e)<1/4)))=_
  rw [field_value]
  change (decide (3≤e.1 ∧ e.1≤e.2.1 ∧ e.2.2≤4*(2*e.1+e.2.1)) &&
    (if decide (e.2.2=0) then true else decide (FieldGrid.field (FieldGrid.dyadicStart (2*e.1+e.2.1)) (e.2.2-1)<1/4)))=_
  by_cases z : e.2.2=0 <;> simp [z,Bool.and_assoc]

def entries : Code ℕ (List Entry) :=
  let r:=compose rangeC (affine 1 1)
  let s:=compose rangeC (affine 12 1)
  CatalogueLists.filterWith (compose cartC (pair r (compose cartC (pair r s)))) (compose allow sndC)

theorem entries_value (cap : ℕ) : entries.val cap=table cap := by
  unfold entries
  rw [CatalogueLists.filter_val]
  simp only [compose,pair,cartC,affine,rangeC,sndC,one_mul]
  exact List.filter_congr (fun e _ => allow_value e)

def values : Code Entry (ℚ×ℚ×ℚ) :=
  pair (compose scaleC fstC) (pair (compose scaleC (left sndC)) fieldC)

def scalesC : Code ℕ (List (ℚ×ℚ×ℚ)) := mapWith entries (compose values sndC)
def scales (cap : ℕ) := scalesC.val cap

theorem scales_value (cap : ℕ) : scales cap=(table cap).map
    (fun e=>(scale e.1,scale e.2.1,FieldGrid.field (FieldGrid.dyadicStart (2*e.1+e.2.1)) e.2.2)) := by
  change (entries.val cap).map (fun e=>values.val e)=_
  rw [entries_value]
  apply List.map_congr_left
  intro e _
  change ((powerLoop (1/2) _).val,(powerLoop (1/2) _).val,fieldC.val e)=_
  rw [power_value,power_value,field_value];rfl

theorem polynomial : ∃ C k : ℕ,∀ cap,width (scales cap)+scalesC.cost cap≤C*(cap+1)^k := by
  obtain ⟨C,k,h⟩ := (P.comp scalesC.cap (.plus .var (.k 1))).power
  exact ⟨C,k,fun cap=>(scalesC.valid cap).trans (h cap)⟩

end MostLikelyDelaunay.CounterTable
