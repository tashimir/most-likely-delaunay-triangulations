-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.BinaryGCD
import MostLikelyDelaunay.SiteRead

namespace MostLikelyDelaunay.CanonicalFraction
open WordMachine LayoutCode BinaryOps BinaryDivision
open SiteFractions

def sign : Op Signed Bool := branch leOp
    (Op.test injectN fst snd (konst false) (konst true)) (konst false)
def magnitude : Op Signed N := branch leOp ((snd.pair fst).comp difference) difference

theorem sign_val (a b : N) : sign.val (a,b)=decide ((a.n:ℤ)-b.n<0) := by
  change (if decide (a.n≤b.n) then if a=b then false else true else false)=_
  obtain ⟨a⟩:=a;obtain ⟨b⟩:=b
  simp only [decide_eq_true_eq,N.mk.injEq]
  split <;> (try split) <;> simp_all <;> omega

theorem magnitude_val (a b : N) : (magnitude.val (a,b)).n=((a.n:ℤ)-b.n).natAbs := by
  change (if decide (a.n≤b.n) then N.mk (b.n-a.n) else N.mk (a.n-b.n)).n=_
  split <;> rename_i h
  · simp only [decide_eq_true_eq] at h
    have eq : (a.n:ℤ)-b.n= -((b.n-a.n:ℕ):ℤ) := by omega
    simp [eq]
  · have eq : (a.n:ℤ)-b.n=((a.n-b.n:ℕ):ℤ) := by
      simp only [decide_eq_true_eq] at h;omega
    simp [eq]

abbrev Parts := Bool × (N×N)
def parts : Op Frac Parts :=
  let mag := fst.comp magnitude
  let d := (mag.pair snd).comp BinaryGCD.gcd
  (fst.comp sign).pair (((mag.pair d).comp quotient).pair ((snd.pair d).comp quotient))

theorem reduced (f : Frac) (hf : proper f) :
    parts.val f=(decide ((val f).num<0),N.mk (val f).num.natAbs,N.mk (val f).den) := by
  let z : ℤ := (f.1.1.n:ℤ)-f.1.2.n
  let d:=f.2.n
  let g:=z.natAbs.gcd d
  have hd:d≠0:=hf
  have identity : val f = mkRat z d := by
    rw [Rat.mkRat_eq_div];simp [val,z,d]
  have num : (val f).num=z/(g:ℤ) := by
    rw [identity,Rat.num_mkRat];simp [hd,g,Nat.gcd_comm]
  have den : (val f).den=d/g := by
    rw [identity,Rat.den_mkRat];simp [hd,g,Nat.gcd_comm]
  have divides : (g:ℤ)∣z:=Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left ..)
  have pos : 0<(g:ℤ) := by exact_mod_cast Nat.gcd_pos_of_pos_right z.natAbs (Nat.pos_of_ne_zero hd)
  have same : (val f).num<0 ↔ z<0 := by
    rw [num]
    exact ⟨fun h=>lt_of_not_ge (fun hz=>(not_lt_of_ge (Int.ediv_nonneg hz pos.le)) h),
           fun hz=>Int.ediv_neg_of_neg_of_pos hz pos⟩
  have size : (val f).num.natAbs=z.natAbs/g := by
    rw [num,Int.natAbs_ediv_of_dvd divides,Int.natAbs_natCast]
  change (sign.val f.1, N.mk ((magnitude.val f.1).n/((magnitude.val f.1).n.gcd d)),
    N.mk (d/((magnitude.val f.1).n.gcd d)))=_
  rw [sign_val,magnitude_val,size,den]
  exact congrArg (fun s:Bool=>(s,N.mk (z.natAbs/g),N.mk (d/g))) (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using same.symm))

end MostLikelyDelaunay.CanonicalFraction
