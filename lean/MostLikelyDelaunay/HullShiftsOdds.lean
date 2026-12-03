-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullMachineCap
import MostLikelyDelaunay.HullMachineFold
import MostLikelyDelaunay.BinaryDivision
import MostLikelyDelaunay.HullTargets

namespace MostLikelyDelaunay.HullShiftsOdds
open LayoutCode RationalMachine SamplerLoop BinaryOps FaceCost
open RationalClearanceBits SiteFractions
open HullMachineCap (natQ)

def floorParts (f : Frac) : ℚ := ((f.1.1.n/f.2.n : ℕ):ℚ) - (((f.1.2.n+f.2.n-1)/f.2.n : ℕ):ℚ)

theorem floor_parts (x : ℚ) : floorParts (SiteRead.fraction x) = (⌊x⌋:ℚ) := by
  obtain ⟨pr,hv⟩:=SiteRead.reads x
  have zero : (SiteRead.fraction x).1.1.n=0 ∨ (SiteRead.fraction x).1.2.n=0 := by
    unfold SiteRead.fraction
    split <;> simp
  unfold floorParts
  unfold SiteFractions.val at hv
  unfold proper at pr
  generalize (SiteRead.fraction x).1.1.n=P at *
  generalize (SiteRead.fraction x).1.2.n=M at *
  generalize (SiteRead.fraction x).2.n=d at *
  have d0 : 0<d := Nat.pos_of_ne_zero pr
  have dq : (0:ℚ)<d := by exact_mod_cast d0
  have dne : (d:ℚ)≠0 := dq.ne'
  have hx : x*d=(P:ℚ)-M := by rw [←hv];field_simp
  have a1 : P/d*d≤P := Nat.div_mul_le_self P d
  have a2 : P<P/d*d+d := Nat.lt_div_mul_add d0
  have a3 : (M+d-1)/d*d≤M+d-1 := Nat.div_mul_le_self _ d
  have a4 : M+d-1<(M+d-1)/d*d+d := Nat.lt_div_mul_add d0
  generalize P/d=c1 at *
  generalize (M+d-1)/d=c2 at *
  have b3 : c2*d<M+d := by omega
  have b4 : M≤c2*d := by omega
  have q1 : (c1:ℚ)*d≤P := by exact_mod_cast a1
  have q2 : (P:ℚ)<c1*d+d := by exact_mod_cast a2
  have q3 : (c2:ℚ)*d<M+d := by exact_mod_cast b3
  have q4 : (M:ℚ)≤c2*d := by exact_mod_cast b4
  have q5 : (0:ℚ)≤c1*d := by positivity
  have q6 : (0:ℚ)≤c2*d := by positivity
  have z' : (P=0 ∧ c1=0) ∨ (M=0 ∧ c2=0) := by
    rcases zero with h|h
    · left
      refine ⟨h,?_⟩
      subst h
      rcases Nat.eq_zero_or_pos c1 with c|c
      · exact c
      · exfalso
        have : d≤c1*d := Nat.le_mul_of_pos_left d c
        omega
    · right
      refine ⟨h,?_⟩
      subst h
      rcases Nat.eq_zero_or_pos c2 with c|c
      · exact c
      · exfalso
        have : d≤c2*d := Nat.le_mul_of_pos_left d c
        omega
  have lo : ((c1:ℚ)-c2)*d≤P-M := by
    rcases z' with ⟨h,k⟩|⟨h,k⟩ <;> subst h k <;> push_cast <;> nlinarith
  have hi : (P:ℚ)-M<((c1:ℚ)-c2+1)*d := by
    rcases z' with ⟨h,k⟩|⟨h,k⟩ <;> subst h k <;> push_cast <;> nlinarith
  have fl : ⌊x⌋=(c1:ℤ)-(c2:ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · exact le_of_mul_le_mul_right (by rw [hx];exact lo) dq
    · exact lt_of_mul_lt_mul_right (by rw [hx];exact hi) dq.le
  rw [fl,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

def floorQ : Op ℚ ℚ :=
  let f : Op ℚ Frac:=physical
  let up : Op ℚ N:=((((f.L.R.pair f.R).comp plus).pair (konst (N.mk 1))).comp
    BinaryDivision.difference)
  let q1:=(f.L.L.pair f.R).comp BinaryDivision.quotient
  let q2:=(up.pair f.R).comp BinaryDivision.quotient
  lift ((q1.pair q2).pair (konst (N.mk 1))) (fun x=>(⌊x⌋:ℚ)) (by
    intro x
    refine ⟨Nat.one_ne_zero,?_⟩
    change floorParts (SiteRead.fraction x)/((1:ℕ):ℚ)=_
    rw [Nat.cast_one,div_one]
    exact floor_parts x)

theorem floorQ_val (x : ℚ) : floorQ.val x=(⌊x⌋:ℚ) := rfl

def twoPow : Op ℕ ℚ := BinarySearch.power.comp natQ

theorem twoPow_val (n : ℕ) : twoPow.val n=(2:ℚ)^n := by
  change ((2^n:ℕ):ℚ)=_
  rw [Nat.cast_pow,Nat.cast_ofNat]

attribute [local irreducible] floorQ twoPow

def dyadicOp : Op (ℚ×ℕ) ℚ :=
  let p:=snd.comp twoPow
  divQ ((mul fst p).comp floorQ) p

theorem dyadicOp_val (x : ℚ) (n : ℕ) : dyadicOp.val (x,n)=HullTargetsPoly.dyadic x n := by
  change floorQ.val (x*twoPow.val n)/twoPow.val n=_
  rw [floorQ_val,twoPow_val]
  rfl

abbrev E := ℚ×ℕ×ℚ×ℚ

def estep : Op E E :=
  let x : Op E ℚ:=fst
  let i : Op E ℕ:=snd.L
  let t : Op E ℚ:=snd.R.L
  let s : Op E ℚ:=snd.R.R
  let i1:=i.add (konst 1)
  x.pair (i1.pair ((divQ (mul t x) (i1.comp rational)).pair (add s t)))

theorem estep_val (x : ℚ) (i : ℕ) (t s : ℚ) :
    estep.val (x,i,t,s)=(x,i+1,t*x/((i+1:ℕ):ℚ),s+t) := rfl

def etrace (p : ℚ×ℕ) (i : ℕ) : E :=
  (p.1,i,p.1^i/(i.factorial:ℚ),∑ j ∈ Finset.range i, p.1^j/(j.factorial:ℚ))

private def einit : Op (ℚ×ℕ) E := fst.pair ((konst 0).pair ((konst 1).pair (konst 0)))

theorem fact_bits (i : ℕ) : bounded (i.factorial:ℚ) (i*i) := by
  apply PlacementCostExpr.nat_bounded
  calc i.factorial ≤ i^i := Nat.factorial_le_pow i
    _ ≤ (2^i)^i := Nat.pow_le_pow_left Nat.lt_two_pow_self.le i
    _ = 2^(i*i) := (pow_mul 2 i i).symm

theorem widen {x : ℚ} {b c : ℕ} (h : bounded x b) (le : b≤c) : bounded x c :=
  h.trans (Nat.pow_le_pow_right (by decide) le)

theorem partial_bits {x : ℚ} {b : ℕ} (hx : bounded x b) (i : ℕ) :
    bounded (x^i/(i.factorial:ℚ)) (i*b+i*i) ∧
      bounded (∑ j ∈ Finset.range i, x^j/(j.factorial:ℚ)) (i*(i*b+i*i+1)) := by
  have term : ∀ i : ℕ, bounded (x^i/(i.factorial:ℚ)) (i*b+i*i) := fun i=>
    divide (HullMachineFold.pow_bits hx i) (fact_bits i)
  refine ⟨term i,?_⟩
  induction i with
  | zero=>
    simp only [Finset.range_zero,Finset.sum_empty,Nat.zero_mul]
    unfold bounded RationalClearance.height;decide
  | succ i ih=>
    rw [Finset.sum_range_succ]
    apply widen (plus ih (term i))
    nlinarith [Nat.zero_le (i*b),Nat.zero_le (i*i),Nat.zero_le b,Nat.zero_le i]

private def eW : P :=
  .times (.k 40) (.times (.plus .var (.k 2)) (.times (.plus .var (.k 2)) (.plus .var (.k 2))))

theorem exp_room (p : ℚ×ℕ) (i : ℕ) (hi : i≤p.2+1) :
    (enc (etrace p i)).length≤eW.atN ((enc (einit.val p)).length+(p.2+1)) := by
  obtain ⟨ht,hs⟩:=partial_bits (bounded_enc p.1) i
  have et:=enc_bounded ht
  have es:=enc_bounded hs
  change (enc (p.1,i,p.1^i/(i.factorial:ℚ),∑ j ∈ Finset.range i, p.1^j/(j.factorial:ℚ))).length≤
    40*(((enc (p.1,(0:ℕ),(1:ℚ),(0:ℚ))).length+(p.2+1)+2)*
      (((enc (p.1,(0:ℕ),(1:ℚ),(0:ℚ))).length+(p.2+1)+2)*
        ((enc (p.1,(0:ℕ),(1:ℚ),(0:ℚ))).length+(p.2+1)+2)))
  simp only [len_pair,len_nat] at *
  set b:=(enc p.1).length
  set M:=2*b+1+(2*0+1+(2*(enc (1:ℚ)).length+1+(enc (0:ℚ)).length))+(p.2+1)
  set T:=(enc (p.1^i/(i.factorial:ℚ))).length
  set S:=(enc (∑ j ∈ Finset.range i, p.1^j/(j.factorial:ℚ))).length
  have hb : b≤M := by omega
  have hiM : i≤M := by omega
  have m1 : i*b≤M*M := Nat.mul_le_mul hiM hb
  have m2 : i*i≤M*M := Nat.mul_le_mul hiM hiM
  have m3 : i*(i*b)≤M*(M*M) := Nat.mul_le_mul hiM m1
  have m4 : i*(i*i)≤M*(M*M) := Nat.mul_le_mul hiM m2
  have eS : S≤5*(i*(i*b)+i*(i*i)+i)+8 := by
    have : i*(i*b+i*i+1)=i*(i*b)+i*(i*i)+i := by ring
    omega
  nlinarith

private def eRun : Op (ℚ×ℕ) E :=
  loop einit (snd.add (konst 1)) estep etrace eW
    (fun p=>by
      change (p.1,0,p.1^0/((Nat.factorial 0:ℕ):ℚ),∑ j ∈ Finset.range 0, p.1^j/(j.factorial:ℚ))=
        (p.1,0,1,0)
      simp)
    (fun p i _=>by
      change (p.1,i+1,p.1^i/(i.factorial:ℚ)*p.1/((i+1:ℕ):ℚ),
        (∑ j ∈ Finset.range i, p.1^j/(j.factorial:ℚ))+p.1^i/(i.factorial:ℚ))=
        (p.1,i+1,p.1^(i+1)/((i+1).factorial:ℚ),∑ j ∈ Finset.range (i+1), p.1^j/(j.factorial:ℚ))
      rw [Finset.sum_range_succ,Nat.factorial_succ]
      simp only [Prod.mk.injEq,true_and,and_true]
      push_cast
      field_simp
      ring)
    (fun p i h=>exp_room p i h)

def expOp : Op (ℚ×ℕ) ℚ := eRun.R.R.R

theorem expOp_val (x : ℚ) (D : ℕ) : expOp.val (x,D)=HullTargetsOdds.expQ D x := by
  change ∑ j ∈ Finset.range (D+1), x^j/(j.factorial:ℚ)=_
  apply Rat.cast_injective (α:=ℝ)
  rw [HullTargetsOdds.expQ_cast,TaylorBounds.partialExp]
  push_cast
  rfl

attribute [local irreducible] dyadicOp expOp

abbrev OI := ℚ×ℚ×N×N×ℕ

def oddsOp : Op OI ℚ :=
  let Bq : Op OI ℚ:=fst
  let ℓ : Op OI ℚ:=snd.L
  let T : Op OI ℚ:=snd.R.L.comp natQ
  let a : Op OI ℚ:=snd.R.R.L.comp natQ
  let q : Op OI ℕ:=snd.R.R.R
  let w:=divQ (mul ℓ a) (add Bq (mul ℓ T))
  ((neg w).pair (q.add (konst 1))).comp expOp

theorem oddsOp_val (Bq ℓ : ℚ) (T a : N) (q : ℕ) :
    oddsOp.val (Bq,ℓ,T,a,q)=HullTargetsOdds.expQ (q+1) (-(ℓ*a.n/(Bq+ℓ*T.n))) := by
  change expOp.val (-(ℓ*(a.n:ℚ)/(Bq+ℓ*(T.n:ℚ))),q+1)=_
  rw [expOp_val]

def roundOdds : Op (ℚ×ℕ) ℚ :=
  ((divQ fst (add (konst 1) fst)).pair (snd.add (konst 2))).comp dyadicOp

theorem roundOdds_val (r : ℚ) (q : ℕ) :
    roundOdds.val (r,q)=HullTargetsPoly.dyadic (r/(1+r)) (q+2) := by
  change dyadicOp.val (r/(1+r),q+2)=_
  rw [dyadicOp_val]

attribute [local irreducible] oddsOp roundOdds

def openingOp : Op OI ℚ := (oddsOp.pair snd.R.R.R).comp roundOdds

theorem openingOp_val (Bq ℓ : ℚ) (T a : N) (q : ℕ) :
    openingOp.val (Bq,ℓ,T,a,q)=HullTargetsOdds.openingQ Bq ℓ T.n a.n q := by
  change roundOdds.val (oddsOp.val (Bq,ℓ,T,a,q),q)=_
  rw [oddsOp_val,roundOdds_val]
  rfl

end MostLikelyDelaunay.HullShiftsOdds
