-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.RationalClearance
import MostLikelyDelaunay.VoronoiSegment

namespace MostLikelyDelaunay.RationalClearanceBits

open RationalClearance GridCurves VoronoiSegment

def bounded (q : ℚ) (bits : ℕ) := height q ≤ 2^bits

def pointBound (x : Point) (bits : ℕ) := bounded x.1 bits ∧ bounded x.2 bits

private theorem pair_bound {q : ℚ} {n d : ℤ} {M : ℕ} (hd : d≠0) (repr : q=Rat.divInt n d)
    (hn : n.natAbs≤M) (hden : d.natAbs≤M) : height q≤M := by
  obtain ⟨k,eqn,eqd⟩ := Rat.num_den_mk hd repr
  have hk : k≠0 := by
    intro hz
    apply hd
    simpa only [hz,zero_mul] using eqd
  have hpos := Int.natAbs_pos.mpr hk
  rw [eqn,Int.natAbs_mul] at hn
  rw [eqd,Int.natAbs_mul,Int.natAbs_natCast] at hden
  exact max_le ((Nat.le_mul_of_pos_left _ hpos).trans hn) ((Nat.le_mul_of_pos_left _ hpos).trans hden)

theorem plus {x y : ℚ} {A B : ℕ} (hx : bounded x A) (hy : bounded y B) :
    bounded (x+y) (A+B+1) := by
  obtain ⟨nx,dx⟩ := max_le_iff.mp hx
  obtain ⟨ny,dy⟩ := max_le_iff.mp hy
  apply pair_bound (mul_ne_zero (Int.natCast_ne_zero.mpr x.den_nz) (Int.natCast_ne_zero.mpr y.den_nz))
    (Rat.add_num_den x y)
  · apply (Int.natAbs_add_le ..).trans
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    rw [pow_succ,pow_add]
    exact (Nat.add_le_add (Nat.mul_le_mul nx dy) (Nat.mul_le_mul dx ny)).trans_eq (by ring)
  · simp only [Int.natAbs_mul,Int.natAbs_natCast]
    rw [pow_succ,pow_add]
    exact (Nat.mul_le_mul dx dy).trans (by omega)

theorem minus {x y : ℚ} {A B : ℕ} (hx : bounded x A) (hy : bounded y B) :
    bounded (x-y) (A+B+1) := by
  rw [sub_eq_add_neg]
  apply plus hx
  simpa only [bounded,height,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,Int.natAbs_neg] using hy

theorem times_bound {x y : ℚ} {A B : ℕ} (hx : bounded x A) (hy : bounded y B) :
    bounded (x*y) (A+B) := by
  obtain ⟨nx,dx⟩ := max_le_iff.mp hx
  obtain ⟨ny,dy⟩ := max_le_iff.mp hy
  apply pair_bound (mul_ne_zero (Int.natCast_ne_zero.mpr x.den_nz) (Int.natCast_ne_zero.mpr y.den_nz))
    (n:=x.num*y.num)
  · rw [←Rat.divInt_mul_divInt,Rat.num_divInt_den,Rat.num_divInt_den]
  · simpa only [Int.natAbs_mul,pow_add] using Nat.mul_le_mul nx ny
  · simpa only [Int.natAbs_mul,Int.natAbs_natCast,pow_add] using Nat.mul_le_mul dx dy

theorem divide {x y : ℚ} {A B : ℕ} (hx : bounded x A) (hy : bounded y B) :
    bounded (x/y) (A+B) := by
  rw [div_eq_mul_inv]
  apply times_bound hx
  by_cases zero : y=0
  · simpa [zero] using hy
  have n := Rat.num_ne_zero.mpr zero
  simpa only [bounded,height,Rat.den_inv_of_ne_zero zero,Rat.num_inv,Int.natAbs_mul,
    Int.natAbs_sign_of_ne_zero n,Int.natAbs_natCast,one_mul,max_comm y.den] using hy

private theorem sq_bound {x c : Point} {B : ℕ} (hx : pointBound x B) (hc : pointBound c B) :
    bounded (sq x c) (8*B+5) := by
  have dx := minus hx.1 hc.1
  have dy := minus hx.2 hc.2
  have h := plus (times_bound dx dx) (times_bound dy dy)
  simpa only [VoronoiSegment.sq,pow_two,show (B+B+1+(B+B+1)+(B+B+1+(B+B+1))+1)=8*B+5 by omega] using h

private theorem gap_bound {c d x : Point} {B : ℕ} (hc : pointBound c B) (hd : pointBound d B)
    (hx : pointBound x B) : bounded (gap c d x) (16*B+11) := by
  have h := minus (sq_bound hx hd) (sq_bound hx hc)
  simpa only [gap,show 8*B+5+(8*B+5)+1=16*B+11 by omega] using h

theorem crossing_bound {c d h v : Point} {B : ℕ} (hc : pointBound c B) (hd : pointBound d B)
    (hh : pointBound h B) (hv : pointBound v B) : bounded (crossing c d h v) (48*B+34) := by
  have a := gap_bound hc hd hh
  have b := gap_bound hc hd hv
  have result := divide a (minus a b)
  simpa only [crossing,show 16*B+11+(16*B+11+(16*B+11)+1)=48*B+34 by omega] using result

theorem first_bound (C : Finset Point) {c h v : Point} {B : ℕ} (hc : pointBound c B)
    (hh : pointBound h B) (hv : pointBound v B) (ds : ∀ d∈C, pointBound d B) :
    bounded (first C c h v) (48*B+34) := by
  have member : first C c h v ∈ times C c h v := Finset.min'_mem ..
  rcases Finset.mem_insert.mp member with one | other
  · rw [one]
    change 1≤2^(48*B+34)
    exact Nat.one_le_pow _ _ (by decide)
  · obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp other
    exact eq ▸ crossing_bound hc (ds d (Finset.mem_filter.mp hd).1) hh hv

theorem along_bound {h v : Point} {t : ℚ} {B K : ℕ} (hh : pointBound h B)
    (hv : pointBound v B) (ht : bounded t K) : pointBound (along h v t) (3*B+K+2) := by
  have component {a b : ℚ} (ha : bounded a B) (hb : bounded b B) :
      bounded (a+t*(b-a)) (3*B+K+2) := by
    have z := plus ha (times_bound ht (minus hb ha))
    simpa only [show B+(K+(B+B+1))+1=3*B+K+2 by omega] using z
  exact ⟨component hh.1 hv.1,component hh.2 hv.2⟩

theorem witness_bound (C : Finset Point) {c h v : Point} {B : ℕ} (hc : pointBound c B)
    (hh : pointBound h B) (hv : pointBound v B) (ds : ∀ d∈C, pointBound d B) :
    pointBound (along h v (first C c h v)) (51*B+36) := by
  have h := along_bound hh hv (first_bound C hc hh hv ds)
  simpa only [show 3*B+(48*B+34)+2=51*B+36 by omega] using h

def digits (n : ℕ) := n.log2+1

private theorem digits_le {n k : ℕ} (positive : 0<k) (hn : n<2^k) : digits n ≤ k := by
  rcases eq_or_ne n 0 with rfl | h
  · change 1≤k
    omega
  · exact (Nat.log2_lt h).mpr hn

theorem binary_digits {q : ℚ} {B : ℕ} (h : bounded q B) :
    digits q.num.natAbs ≤ B+1 ∧ digits q.den ≤ B+1 := by
  have enlarge : (2:ℕ)^B < 2^(B+1) := by
    rw [pow_succ]
    have : 0<(2:ℕ)^B := by positivity
    omega
  obtain ⟨num,den⟩ := max_le_iff.mp h
  exact ⟨digits_le (by omega) (num.trans_lt enlarge),digits_le (by omega) (den.trans_lt enlarge)⟩

theorem witness_bits (C : Finset Point) {c h v : Point} {B : ℕ} (hc : pointBound c B)
    (hh : pointBound h B) (hv : pointBound v B) (ds : ∀ d∈C, pointBound d B) :
    let x := along h v (first C c h v)
    digits x.1.num.natAbs ≤ 51*B+37 ∧ digits x.1.den ≤ 51*B+37 ∧
    digits x.2.num.natAbs ≤ 51*B+37 ∧ digits x.2.den ≤ 51*B+37 := by
  obtain ⟨a,b⟩ := witness_bound C hc hh hv ds
  exact ⟨(binary_digits a).1,(binary_digits a).2,binary_digits b⟩

theorem box_bits {x : Point} {B K : ℕ} (gs : List Constraint)
    (xb : pointBound x K) (le : B≤K) (coeff : ∀ g∈gs, ∀ z∈data g, bounded z B) :
    digits (16*(maxHeight (inputs x gs))^10) ≤ 10*K+5 := by
  apply digits_le (by omega)
  apply denominator_budget
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact xb.1
  rcases List.mem_cons.mp hz with rfl | hz
  · exact xb.2
  obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp hz
  exact (coeff g hg z mem).trans (Nat.pow_le_pow_right (by decide) le)

theorem box_denominator_bits (C : Finset Point) {c h v : Point} (gs : List Constraint) {B : ℕ}
    (hc : pointBound c B) (hh : pointBound h B) (hv : pointBound v B)
    (ds : ∀ d∈C, pointBound d B) (coeff : ∀ g∈gs, ∀ z∈data g, bounded z B) :
    let x := along h v (first C c h v)
    digits (16*(maxHeight (inputs x gs))^10) ≤ 510*B+365 := by
  have h := box_bits gs (witness_bound C hc hh hv ds) (by omega) coeff
  simpa only [show 10*(51*B+36)+5=510*B+365 by omega] using h

end MostLikelyDelaunay.RationalClearanceBits
