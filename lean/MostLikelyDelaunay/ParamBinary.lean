-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ParamArithmetic
namespace MostLikelyDelaunay.ParamBinary
open ParamArithmetic FaceCost FaceCost.Code RationalClearance RationalClearanceBits BitArithmeticWords
open scoped ParamArithmetic

private def iter (z : ℚ) : ℕ→Meter ℚ
  | 0=>⟨1,2⟩
  | k+1=>
    let t:=iter z k
    ⟨mulOp.val (t.val,z),t.cost+mulOp.cost (t.val,z)+3⟩

private theorem iter_val (z : ℚ) (k : ℕ) : (iter z k).val=z^k := by
  induction k with
  | zero=>simp [iter]
  | succ k ih=>change (iter z k).val*z=_;rw [ih,pow_succ]

private theorem pw {z : ℚ} {B : ℕ} (h : bounded z B) (k : ℕ) : bounded (z^k) (k*B) := by
  induction k with
  | zero=>simpa only [pow_zero,Nat.zero_mul] using (show bounded 1 0 by unfold bounded;decide)
  | succ k ih=>rw [pow_succ,Nat.succ_mul];exact times_bound ih h

private theorem work (z : ℚ) (k b : ℕ) (kb : k≤b) :
    (iter z k).cost≤2+k*(arithP.atN ((b+1)*(width z+1)+2)+3) := by
  induction k with
  | zero=>simp [iter]
  | succ k ih=>
    have h:=ih (by omega)
    have p:=widthBound (pw (ratBound z) k)
    have rank : width ((iter z k).val,z)≤(b+1)*(width z+1)+2 := by
      rw [iter_val];change width (z^k)+width z+1≤_
      have := Nat.mul_le_mul_right (width z) (show k≤b by omega)
      rw [Nat.add_mul,Nat.mul_add];omega
    have cost:=arithP.monotone rank
    change (iter z k).cost+arithP.atN (width ((iter z k).val,z))+3≤_
    rw [Nat.succ_mul];omega

def rationalPower (z : ℚ) : Code ℕ ℚ where
  val n:=(iter z n).val
  cost n:=(iter z n).cost
  cap:=
    let s:=.plus (.times .var (.k (width z+1))) (.k 2)
    .plus (.plus s (.k 2)) (.times .var (.plus (.comp arithP s) (.k 3)))
  valid n:=by
    have h:=work z n n le_rfl
    have w:=widthBound (pw (ratBound z) n)
    change width (iter z n).val+(iter z n).cost≤((n+1)*(width z+1)+2+2)+(n+1)*(arithP.atN ((n+1)*(width z+1)+2)+3)
    rw [iter_val]
    have pa := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ (width z))
    change n*width z≤(n+1)*(width z+1) at pa
    have pb := Nat.mul_le_mul_right (arithP.atN ((n+1)*(width z+1)+2)+3) (Nat.le_succ n)
    change n*(arithP.atN ((n+1)*(width z+1)+2)+3)≤(n+1)*(arithP.atN ((n+1)*(width z+1)+2)+3) at pb
    omega

@[simp] theorem rationalPower_val (z : ℚ) (k : ℕ) : (rationalPower z).val k=z^k :=iter_val z k

def inverseLog : Code ℚ ℕ := primitive (fun t=>Nat.clog 2 (height t⁻¹)) 4 (by
  intro t
  have one : bounded 1 0 := by unfold bounded;decide
  have inv:=divide one (ratBound t)
  rw [one_div,zero_add] at inv
  have le:Nat.clog 2 (height t⁻¹)≤width t := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 inv
  change Nat.clog 2 (height t⁻¹)+1 ≤ _;omega)

end MostLikelyDelaunay.ParamBinary
