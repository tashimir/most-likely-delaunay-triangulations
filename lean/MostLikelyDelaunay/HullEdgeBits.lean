-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullClearEdge
import MostLikelyDelaunay.HullTaylorBits

namespace MostLikelyDelaunay.HullEdgeBits
open HullEdgePolynomial HullQuadraticMoments HullClearEdge
open HullIntegerPowers HullTaylorBits MvPolynomial
open RationalClearance RationalClearanceBits
noncomputable section

def width (k a t : ℕ) := (coefficientBits k a (15+a)+15+t)+(t+k*k+a*k)

private theorem int_fits (z : ℤ) {k : ℕ} (h : |z|≤(2:ℤ)^k) : bounded (z:ℚ) k := by
  have n : z.natAbs≤2^k := by exact_mod_cast (show (z.natAbs:ℤ)≤(2:ℤ)^k by rwa [Int.natCast_natAbs])
  change max (z:ℚ).num.natAbs (z:ℚ).den≤2^k
  simpa only [Rat.num_intCast,Rat.den_intCast,max_le_iff] using And.intro n (Nat.one_le_pow k 2 (by decide))

theorem actual_coefficients (e : Edge) (R k b : ℕ)
    (argIn : leaves b (arg e R)) (preIn : leaves b (pre e R)) (f : Index) :
    bounded ((approximation e R k).coeff f) (width k (weight b (arg e R)) (weight b (pre e R))) := by
  let a:=arg e R; let t:=pre e R
  let h:=weight b a; let j:=weight b t
  let A:=clear a; let T:=clear t
  let Z:=numerator A.1 A.2 k
  let W:=T.1*Z
  let den:=T.2*denominator A.2 k
  have degA : a.degree=6 := rfl
  have degT : t.degree=3 := rfl
  have cards (s : Expression) (sd : s.degree≤6) : (clear s).1.support.card≤2^15 :=
    (HullClearEdge.card _).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right ((deg s).trans sd) 1) 5).trans (by decide))
  obtain ⟨qa,az⟩:=bounded_clear a b argIn degA.le
  obtain ⟨qt,tz⟩:=bounded_clear t b preIn (by rw [degT];decide)
  have pA : 0<A.2 := pos a
  have pT : 0<T.2 := pos t
  have denPos : 0<den := by dsimp only [den,denominator]; exact Nat.mul_pos pT (Nat.mul_pos (Nat.factorial_pos _) (pow_pos pA _))
  have ab : A.1.support.card*2^h≤2^(15+h) := by rw [pow_add];gcongr;exact cards a degA.le
  have N (s : Index) : |Z.coeff s|≤(2:ℤ)^(coefficientBits k h (15+h)) :=
    numerator_bound A.1 (fun i _=>az i) ab pA qa k s
  have mult:=update_le T.1 Z f (A:=2^j) (Z:=2^(coefficientBits k h (15+h)))
    (fun i _=>by exact_mod_cast tz i) (fun i=>by exact_mod_cast N i)
  have wn : |W.coeff f| ≤ (2:ℤ)^(coefficientBits k h (15+h)+15+j) := by
    dsimp only [W];rw [mul_comm]
    refine mult.trans ?_
    exact_mod_cast (show T.1.support.card*2^j*2^(coefficientBits k h (15+h))≤2^(coefficientBits k h (15+h)+15+j) by
      rw [pow_add,pow_add]
      calc _ ≤ 2^15*2^j*2^(coefficientBits k h (15+h)) := by gcongr;exact cards t (by rw [degT];decide)
           _=_ := by ring)
  have dn : den≤2^(j+k*k+h*k) := by
    rw [show j+k*k+h*k=j+(k*k+h*k) by omega,pow_add]
    exact Nat.mul_le_mul qt (denominator_bound qa k)
  have identity : map (Int.castRingHom ℚ) W=C (den:ℚ)*approximation e R k := by
    have inv : C ((A.2:ℚ)⁻¹)*map (Int.castRingHom ℚ) A.1=a.poly := by
      rw [spec a,←mul_assoc,←C_mul,inv_mul_cancel₀ (by exact_mod_cast pA.ne'),C_1,one_mul]
    dsimp only [W,Z,den]
    rw [map_mul,numerator_correct A.1 pA,inv,spec t]
    change _=C ((T.2*denominator A.2 k:ℕ):ℚ)*(t.poly*taylor a.poly k)
    rw [Nat.cast_mul,C_mul];ring
  have link := congrArg (fun z : Poly=>z.coeff f) identity
  simp only [coeff_map,Int.coe_castRingHom,coeff_C_mul] at link
  have hit : (approximation e R k).coeff f=(W.coeff f:ℚ)/(den:ℚ) :=
    (eq_div_iff (by exact_mod_cast denPos.ne')).2 ((mul_comm ..).trans link.symm)
  rw [hit]
  exact divide (int_fits _ wn) (PlacementCostExpr.nat_bounded dn)

end
end MostLikelyDelaunay.HullEdgeBits
