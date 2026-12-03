-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.BinarySearch

namespace MostLikelyDelaunay.BinaryDivision
open LayoutCode BinaryOps BinarySearch

private def subTest : Op (Args×N) Bool :=
  (((fst.R.pair snd).comp plus).pair fst.L).comp leOp
private def divTest : Op (Args×N) Bool :=
  Op.test injectN fst.R (konst (N.mk 0)) (konst false)
    ((((snd.pair fst.R).comp BinaryMul.product).pair fst.L).comp leOp)

def difference : Op Args N where
  val p := ⟨p.1.n-p.2.n⟩
  tm := machine subTest
  run p := by
    apply exact subTest (fun p=>p.1.n-p.2.n) _ _ p
    · intro a k h
      change decide (a.2.n+k.n≤a.1.n)=true ↔ _
      simp only [decide_eq_true_eq];omega
    · intro a;exact Nat.sub_le _ _

def quotient : Op Args N where
  val p := ⟨p.1.n/p.2.n⟩
  tm := machine divTest
  run p := by
    apply exact divTest (fun p=>p.1.n/p.2.n) _ _ p
    · intro a k h
      change (if a.2=N.mk 0 then false else decide (k.n*a.2.n≤a.1.n))=true ↔ _
      by_cases z : a.2.n=0
      · have eq:a.2=N.mk 0:=congrArg N.mk z
        simp [eq,Nat.ne_of_gt h]
      · have ne : a.2≠N.mk 0:= fun e=>z (congrArg N.n e)
        simp only [ne,↓reduceIte,decide_eq_true_eq]
        exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero z)).symm
    · intro a;exact Nat.div_le_self _ _

def remainder : Op Args N :=
  (fst.pair ((quotient.pair snd).comp BinaryMul.product)).comp difference

theorem mod_val (a b : N) : (remainder.val (a,b)).n=a.n%b.n := by
  change a.n-(a.n/b.n)*b.n=a.n%b.n
  have h:=Nat.mod_add_div a.n b.n
  rw [Nat.mul_comm] at h
  omega

end MostLikelyDelaunay.BinaryDivision
