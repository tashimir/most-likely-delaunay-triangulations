-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullIntegerPowers
import MostLikelyDelaunay.HullMomentBits
set_option maxHeartbeats 800000

namespace MostLikelyDelaunay.HullClearEdge
open HullEdgePolynomial HullQuadraticMoments HullIntegerPowers
open RationalClearance RationalClearanceBits MvPolynomial
noncomputable section

def clear : Expression → ZPoly × ℕ
  | .c a => (C a.num,a.den)
  | .var i => (X i,1)
  | .add a b =>
      let A:=clear a
      let B:=clear b
      (C (B.2:ℤ)*A.1+C (A.2:ℤ)*B.1,A.2*B.2)
  | .mul a b =>
      let A:=clear a
      let B:=clear b
      (A.1*B.1,A.2*B.2)

theorem pos (a : Expression) : 0<(clear a).2 := by
  induction a with
  | c z=>exact z.pos
  | var i=>exact Nat.zero_lt_one
  | add a b ha hb | mul a b ha hb=>exact Nat.mul_pos ha hb

theorem spec (a : Expression) :
    map (Int.castRingHom ℚ) (clear a).1 = C ((clear a).2:ℚ)*a.poly := by
  induction a with
  | c z=>
    change map _ (C z.num) = C ((z.den:ℕ):ℚ)*C z
    rw [map_C,←map_mul]
    congr 1
    change (z.num:ℚ)=z.den*z
    rw [mul_comm,Rat.mul_den_eq_num]
  | var i=>simp [clear,Expression.poly]
  | add a b ha hb=>
    simp only [clear,Expression.poly,map_add,map_mul,map_C,Int.coe_castRingHom,Int.cast_natCast,ha,hb,Nat.cast_mul]
    ring
  | mul a b ha hb=>
    simp only [clear,Expression.poly,map_mul,ha,hb,Nat.cast_mul]
    ring

theorem deg (a : Expression) : (clear a).1.totalDegree≤a.degree := by
  induction a with
  | c z=>exact (totalDegree_C (σ:=Fin 5) z.num).le
  | var i=>simp [clear,Expression.degree]
  | mul a b ha hb=>exact (totalDegree_mul ..).trans (Nat.add_le_add ha hb)
  | add a b ha hb=>
    apply (totalDegree_add ..).trans (max_le_max _ _)
    · apply (totalDegree_mul ..).trans
      simpa only [totalDegree_C,zero_add] using ha
    · apply (totalDegree_mul ..).trans
      simpa only [totalDegree_C,zero_add] using hb

theorem card (p : ZPoly) : p.support.card≤(p.totalDegree+1)^5 := by
  let code : (e:p.support)→(Fin 5→ Fin (p.totalDegree+1)) := fun e i=>
    ⟨e.val i,Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i e.property).trans (degreeOf_le_totalDegree p i))⟩
  have inj : Function.Injective code := by
    intro a b h;apply Subtype.ext;ext i;exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective code inj

def weight (b : ℕ) : Expression→ℕ
  | .c _ | .var _=>b+1
  | .add a t | .mul a t=>weight b a+weight b t+15

def leaves (b : ℕ) : Expression→Prop
  | .c z=>bounded z b | .var _=>True | .add a t | .mul a t=>leaves b a ∧ leaves b t

theorem bounded_clear (a : Expression) (b : ℕ) (input : leaves b a) (degree : a.degree≤6) :
    (clear a).2≤2^(weight b a) ∧ ∀e:Index,|(clear a).1.coeff e|≤(2:ℤ)^(weight b a) := by
  induction a with
  | c z=>
    obtain ⟨hn,hd⟩:=max_le_iff.mp input
    refine ⟨hd.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),?_⟩
    intro e
    change |(C z.num).coeff e|≤(2:ℤ)^(b+1)
    rw [coeff_C]
    split_ifs
    · rw [←Int.natCast_natAbs]
      exact_mod_cast (hn.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    · rw [abs_zero];positivity
  | var i=>
    refine ⟨Nat.one_le_pow _ 2 (by decide),?_⟩
    intro e
    change |(X i:ZPoly).coeff e|≤(2:ℤ)^(b+1)
    rw [coeff_X]
    split_ifs
    · rw [abs_one];exact one_le_pow₀ (by norm_num : (1:ℤ)≤2)
    · rw [abs_zero];positivity
  | add a t ha ht=>
    obtain ⟨ad,an⟩:=ha input.1 (le_trans (le_max_left ..) degree)
    obtain ⟨td,tn⟩:=ht input.2 (le_trans (le_max_right ..) degree)
    have lim : (2^weight b a:ℕ)*2^weight b t≤2^(weight b (.add a t)) := by
      rw [←pow_add];apply Nat.pow_le_pow_right (by decide);dsimp [weight];omega
    refine ⟨(Nat.mul_le_mul ad td).trans lim,?_⟩
    intro e
    change |(C ((clear t).2:ℤ)*(clear a).1).coeff e+
      (C ((clear a).2:ℤ)*(clear t).1).coeff e|≤(2:ℤ)^(weight b a+weight b t+15)
    rw [coeff_C_mul,coeff_C_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤((clear t).2:ℤ)),abs_of_nonneg (by positivity : 0≤((clear a).2:ℤ))]
    have at' : ((clear t).2:ℤ)≤2^weight b t := by exact_mod_cast td
    have aa' : ((clear a).2:ℤ)≤2^weight b a := by exact_mod_cast ad
    calc
      ((clear t).2:ℤ)*|(clear a).1.coeff e|+((clear a).2:ℤ)*|(clear t).1.coeff e|≤
         2^weight b t*2^weight b a+2^weight b a*2^weight b t :=
         add_le_add (mul_le_mul at' (an e) (abs_nonneg _) (by positivity))
           (mul_le_mul aa' (tn e) (abs_nonneg _) (by positivity))
      _≤(2:ℤ)^(weight b a + weight b t + 15) := by rw [pow_add,pow_add];nlinarith [show 0≤(2:ℤ)^weight b a*2^weight b t by positivity]
  | mul a t ha ht=>
    have da : a.degree≤6 := by change a.degree+t.degree≤6 at degree;omega
    have dt : t.degree≤6 := by change a.degree+t.degree≤6 at degree;omega
    obtain ⟨ad,an⟩:=ha input.1 da
    obtain ⟨td,tn⟩:=ht input.2 dt
    have lim : (2^weight b a:ℕ)*2^weight b t≤2^(weight b (.mul a t)) := by
      rw [←pow_add];apply Nat.pow_le_pow_right (by decide);dsimp [weight];omega
    refine ⟨(Nat.mul_le_mul ad td).trans lim,?_⟩
    intro e
    have cardt : (clear t).1.support.card≤2^15 :=
      (card _).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right ((deg t).trans dt) 1) 5).trans (by decide))
    have rr:=HullIntegerPowers.update_le (clear t).1 (clear a).1 e
      (A:=2^weight b t) (Z:=2^weight b a) (fun f _=>by exact_mod_cast tn f) (fun f=>by exact_mod_cast an f)
    refine rr.trans ?_
    exact_mod_cast (show (clear t).1.support.card*2^weight b t*2^weight b a≤2^weight b (.mul a t) by
      change _ ≤ 2^(weight b a + weight b t + 15)
      rw [pow_add,pow_add]
      calc _≤2^15*2^weight b t*2^weight b a := by gcongr
           _=_ := by ring)

end
end MostLikelyDelaunay.HullClearEdge
