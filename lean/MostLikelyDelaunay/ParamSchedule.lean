-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ParamCutoff
import MostLikelyDelaunay.ParamBinary
import MostLikelyDelaunay.Prepared
import MostLikelyDelaunay.CapSize

namespace MostLikelyDelaunay.ParamSchedule
open ParamArithmetic ParamCutoff ParamBinary
open FaceCost FaceCost.Code SingleSchedule CandidateTemplate GridEdgeListProducer
open scoped ParamArithmetic

private theorem frac (z : ℚ) (h : 0<z) : (z:ℝ)=(z.num.natAbs:ℝ)/z.den := by
  have pos : 0≤z.num := (Rat.num_pos.mpr h).le
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast pos : 0≤(z.num:ℝ))]
  exact_mod_cast z.num_div_den.symm

def coarse (F : Constants) := powN roundPow F.K
private def R (F : Constants) (m : ℕ) := (2^Nat.clog 2 (m+1))^F.K

theorem coarse_val (F : Constants) (m : ℕ) : (coarse F).val m=(2^Nat.clog 2 (m+1))^F.K := by
  simp [coarse]

private theorem positiveR (F : Constants) (m : ℕ) : 0<R F m := by unfold R;positivity

private theorem rational_scale (F : Constants) (m : ℕ) :
    Enumerated.scale (F.K*Nat.clog 2 (m+1)) = 1/(R F m:ℚ) := by
  simp only [R,Enumerated.scale,div_pow,one_pow,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
  rw [Nat.mul_comm]

def capCode (F : Constants) : Code ℕ ℕ :=
  compose (code 3 F.a F.exponent.num.natAbs F.exponent.den)
    (pair (constC F.c.num.natAbs) (mulN (constC (2*F.c.den)) (coarse F)))

theorem cap_exact (F : Constants) (he : 0<F.exponent) (hc : 0<F.c) (raw : List Arc) :
    (capCode F).val (Suitable.budget raw)=bound F raw := by
  let m:=Suitable.budget raw
  have e : (coarse F).val m=R F m :=coarse_val F m
  change (code _ _ _ _).val (F.c.num.natAbs,2*F.c.den*(coarse F).val m)=_
  rw [e,first3 _ _ _ _ _ (Int.natAbs_pos.mpr (Rat.num_pos.mpr he).ne') F.exponent.pos
    (Int.natAbs_pos.mpr (Rat.num_pos.mpr hc).ne') (by have := positiveR F m;positivity),
    bound_eq F he hc,←frac _ he]
  unfold Suitable.limit
  rw [show DyadicScales.scale (F.K*Nat.clog 2 (m+1))=((Enumerated.scale (F.K*Nat.clog 2 (m+1)) : ℚ):ℝ) from (Enumerated.cast_scale _).symm,rational_scale]
  congr 1
  rw [frac F.c hc];push_cast;ring

def coeff (F : Constants) := F.d*F.c/8

def margin (F : Constants) : Code ℕ (ℕ×ℕ) :=
  let v:= mulN (constC (coeff F).den) (powN (coarse F) 2)
  ifC (testLE (constC (2*(coeff F).num.natAbs)) v)
    (pair (constC (coeff F).num.natAbs) v) (constC (1,2))

private theorem threshold_eq (F : Constants) (m : ℕ) : Suitable.threshold F.c F.d F.K m =
    min (coeff F/(R F m:ℚ)^2) (1/2) := by
  rw [Suitable.threshold,rational_scale]
  unfold coeff;congr 1;ring

private theorem margin_exact (F : Constants) (m : ℕ) (hb : 0<Suitable.threshold F.c F.d F.K m) :
    let uv:=(margin F).val m
    0<uv.1 ∧ 0<uv.2 ∧ (uv.1:ℝ)/uv.2= (Suitable.threshold F.c F.d F.K m:ℝ) := by
  set g:=coeff F
  have rr:=positiveR F m
  have gr : 0< g := by
    rw [threshold_eq,lt_min_iff] at hb
    exact (div_pos_iff_of_pos_right (by positivity : 0<(R F m:ℚ)^2)).mp hb.1
  have gn:=Int.natAbs_pos.mpr (Rat.num_pos.mpr gr).ne'
  have gd:=g.pos
  let v:=g.den*(R F m)^2
  have vp : 0<v := Nat.mul_pos gd (pow_pos rr _)
  have mass : (Suitable.threshold F.c F.d F.K m:ℝ)=min ((g.num.natAbs:ℝ)/v) (1/2) := by
    rw [threshold_eq];push_cast;rw [frac g gr];congr 1;unfold v;push_cast;ring
  have read : (margin F).val m = (if 2*g.num.natAbs≤v then (g.num.natAbs,v) else (1,2)) := by
    change (if decide (2*g.num.natAbs≤g.den*((powN (coarse F) 2).val m)) then (g.num.natAbs,g.den*((powN (coarse F) 2).val m)) else (1,2))=_
    rw [powN_val,show (coarse F).val m=R F m from coarse_val F m]
    simp only [decide_eq_true_eq];rfl
  rw [read]
  by_cases yes:2*g.num.natAbs≤v
  · simp only [yes,ite_true];refine ⟨gn,vp,?_⟩;rw [mass,min_eq_left]
    apply (div_le_div_iff₀ (by exact_mod_cast vp : 0<(v:ℝ)) (by norm_num : (0:ℝ)<2)).2
    have := show 2*(g.num.natAbs:ℝ)≤(v:ℝ) by exact_mod_cast yes
    linarith
  · simp only [yes,ite_false];refine ⟨by decide,by decide,?_⟩;rw [mass,min_eq_right]
    · norm_num
    · apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) (by exact_mod_cast vp : 0<(v:ℝ))).2
      have := show (v:ℝ)<2*(g.num.natAbs:ℝ) by exact_mod_cast Nat.lt_of_not_ge yes
      linarith

def betaCode (F : Constants) : Code ℕ ℚ :=
  compose (divQ (compose natRat fstC) (compose natRat sndC)) (margin F)

theorem beta_exact (F : Constants) (m : ℕ) (h : 0<Suitable.threshold F.c F.d F.K m) :
    (betaCode F).val m=Suitable.threshold F.c F.d F.K m := by
  have e:=(margin_exact F m h).2.2
  change (((margin F).val m).1:ℚ)/((margin F).val m).2=_
  apply Rat.cast_injective (α:=ℝ)
  simpa only [Rat.cast_div,Rat.cast_natCast] using e

def indexCode (F : Constants) : Code (ℕ×ℕ) ℕ :=
  let uv:=compose (margin F) fstC
  compose (code 1 F.tailC F.tailPower.num.natAbs F.tailPower.den)
    (pair (left uv) (mulN (mulN (right uv) (constC 256)) sndC))

theorem index_exact (F : Constants) (hg : 0<F.tailPower) (m n : ℕ) (hn : 0<n)
    (hb : 0<Suitable.threshold F.c F.d F.K m) :
    (indexCode F).val (m,n)=StabilityTuning.index F.tailC F.tailPower (Suitable.threshold F.c F.d F.K m) n := by
  let uv:=(margin F).val m
  let beta:=Suitable.threshold F.c F.d F.K m
  obtain ⟨hu,hv,eq⟩:=margin_exact F m hb
  have gb:=Int.natAbs_pos.mpr (Rat.num_pos.mpr hg).ne'
  have bb:=Int.natAbs_pos.mpr (Rat.num_pos.mpr hb).ne'
  change (code 1 _ _ _).val (uv.1,uv.2*256*n)=GeometricPrecision.radiusIndex F.tailC 1 _ _ beta.num.natAbs beta.den n
  rw [first1 _ _ _ _ _ gb F.tailPower.pos hu (by dsimp [uv];positivity),
      GeometricPrecision.radiusIndex_correct _ _ _ _ _ _ _ (by decide) gb F.tailPower.pos bb beta.pos hn]
  simp only [Nat.cast_one,div_one]
  congr 1
  rw [←frac beta hb,←eq]
  change (uv.1:ℝ)/((uv.2*256*n:ℕ):ℝ)=((uv.1:ℝ)/uv.2)/(256*n)
  push_cast;ring

end MostLikelyDelaunay.ParamSchedule
