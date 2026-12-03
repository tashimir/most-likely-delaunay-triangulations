-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.QuantilePhi

namespace MostLikelyDelaunay.QuantileSearch
open WordMachine TMCall LayoutCode BinaryOps RationalMachine
open SamplerLoop NormalSearch NormalQuantiles NormalCDF
open FaceCost RationalClearanceBits QuantilePhi

def tol (Q : ℕ) : ℚ := 1/(8*(Q:ℚ))

abbrev S := N × ℚ × ℚ × ℚ × ℚ

abbrev In := N × ℚ

def st (Q : ℕ) (v : ℚ) (d : NormalSearch.Dyadic) : S :=
  (N.mk Q, v, tol Q, d.value, (cutoff Q : ℚ)/(2:ℚ)^d.level)

def step : Op S S :=
  let Q : Op S N := fst
  let v : Op S ℚ := snd.L
  let τ : Op S ℚ := snd.R.L
  let x : Op S ℚ := snd.R.R.L
  let h : Op S ℚ := snd.R.R.R
  let y := (Q.pair x).comp cdf
  let half := divQ h (konst 2)
  let advance := branch (ltQ y v) (add x half) (sub x half)
  branch (leQ (absQ (sub y v)) τ) var (Q.pair (v.pair (τ.pair (advance.pair half))))

theorem step_val (Q : ℕ) (v τ x h : ℚ) :
    step.val (N.mk Q, v, τ, x, h) =
      if |value Q x - v| ≤ τ then (N.mk Q, v, τ, x, h)
      else (N.mk Q, v, τ, if value Q x < v then x + h/2 else x - h/2, h/2) := by
  change (if decide (|cdf.val (N.mk Q, x) - v| ≤ τ) then (N.mk Q, v, τ, x, h)
     else (N.mk Q, v, τ, if decide (cdf.val (N.mk Q, x) < v) then x + h/2 else x - h/2, h/2)) = _
  simp only [cdf_val, decide_eq_true_eq]

private theorem go_up (K s : ℕ) (a : ℤ) :
    (NormalSearch.Dyadic.mk a s).value+((K:ℚ)/(2:ℚ)^s)/2 =
      (NormalSearch.Dyadic.mk (2*a+K) (s+1)).value := by
  simp only [NormalSearch.Dyadic.value, pow_succ, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]
  field_simp

private theorem go_down (K s : ℕ) (a : ℤ) :
    (NormalSearch.Dyadic.mk a s).value-((K:ℚ)/(2:ℚ)^s)/2 =
      (NormalSearch.Dyadic.mk (2*a-K) (s+1)).value := by
  simp only [NormalSearch.Dyadic.value, pow_succ, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]
  field_simp

private theorem go_half (K s : ℕ) : ((K:ℚ)/(2:ℚ)^s)/2=(K:ℚ)/(2:ℚ)^(s+1) := by
  simp [pow_succ,div_div]

private theorem kept {x : S} (h : step.val x=x) (n : ℕ) : step.val^[n] x=x := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply,h,ih]

theorem trace (Q : ℕ) (v : ℚ) (s : ℕ) (a : ℤ) (n : ℕ) :
    step.val^[n] (st Q v ⟨a,s⟩) =
      st Q v (search (value Q) v (tol Q) (cutoff Q) s a n).point := by
  induction n generalizing s a with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply]
    simp only [search]
    split
    next close =>
      have fixed : step.val (st Q v ⟨a,s⟩)=st Q v ⟨a,s⟩ := by
        unfold st
        rw [step_val,ite_eq_left close]
      rw [fixed,kept fixed]
    next far =>
      split
      next left =>
        have next : step.val (st Q v ⟨a,s⟩)=st Q v ⟨2*a+cutoff Q,s+1⟩ := by
          unfold st
          rw [step_val,ite_eq_right far,ite_eq_left left,go_up,go_half]
        exact next ▸ ih (s+1) (2*a+cutoff Q)
      next right =>
        have next : step.val (st Q v ⟨a,s⟩)=st Q v ⟨2*a-cutoff Q,s+1⟩ := by
          unfold st
          rw [step_val,ite_eq_right far,ite_eq_right right,go_down,go_half]
        exact next ▸ ih (s+1) (2*a-cutoff Q)

private theorem powBound (s : ℕ) : bounded ((2:ℚ)^s) s := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    PlacementCostExpr.nat_bounded (show (2:ℕ)^s≤2^s from le_rfl)

private theorem absBound {a : ℤ} {K s : ℕ} (fits : |a|+(K:ℤ)≤K*2^s) :
    bounded (NormalSearch.Dyadic.value ⟨a,s⟩) (K+s+s) := by
  have ab : a.natAbs≤K*2^s:=by
    exact_mod_cast (show (a.natAbs:ℤ)≤(K:ℤ)*2^s by rw [Int.natCast_natAbs];linarith)
  have num : bounded (a:ℚ) (K+s) := by
    simp only [bounded,RationalClearance.height,Rat.num_intCast,Rat.den_intCast,max_le_iff,pow_add]
    exact ⟨ab.trans (Nat.mul_le_mul_right (2^s) Nat.lt_two_pow_self.le),
      Nat.one_le_of_lt (by positivity)⟩
  exact divide num (powBound s)

private def init : Op In S :=
  let Q : Op In N := fst
  let K : Op In ℚ := ((Q.comp sizeN).add (konst 2)).comp rational
  Q.pair (snd.pair ((divQ (konst 1) (mul (konst 8) (Q.comp ratN))).pair ((konst (0:ℚ)).pair K)))

private theorem start (p : In) : st p.1.n p.2 ⟨0,0⟩ = init.val p := by
  obtain ⟨⟨Q⟩, v⟩ := p
  change (N.mk Q, v, tol Q, NormalSearch.Dyadic.value ⟨0,0⟩, ((cutoff Q:ℕ):ℚ)/(2:ℚ)^0) =
    (N.mk Q, v, 1/(8*(Q:ℚ)), (0:ℚ), ((Q.size+2:ℕ):ℚ))
  simp [tol, cutoff, NormalSearch.Dyadic.value]

private def ticks : Op In ℕ := ((fst.comp sizeN).add (fst.comp sizeN)).add (konst 6)

private theorem ticks_val (p : In) : ticks.val p = depth p.1.n := by
  change p.1.n.size+p.1.n.size+6 = 2*p.1.n.size+6
  omega

private def W : P := .plus (.times (.k 40) .var) (.k 24)

private theorem room (Q : ℕ) (v : ℚ) (i : ℕ) (hi : i ≤ depth Q) :
    (enc (step.val^[i] (st Q v ⟨0,0⟩))).length ≤
      W.atN ((enc (init.val (N.mk Q, v))).length + depth Q) := by
  rw [trace, ← start (N.mk Q, v)]
  let z := search (value Q) v (tol Q) (cutoff Q) 0 0 i
  obtain ⟨_, hs, hf⟩ := budget (value Q) v (tol Q) (cutoff Q) 0 0 i (by simp)
  change z.point.level ≤ 0+i at hs
  change |z.point.num|+(cutoff Q:ℤ) ≤ (cutoff Q:ℤ)*2^z.point.level at hf
  have hx := enc_bounded (absBound hf)
  change (enc z.point.value).length ≤ _ at hx
  have hr := enc_bounded (divide (PlacementCostExpr.nat_bounded (n:=cutoff Q)
    Nat.lt_two_pow_self.le) (powBound z.point.level))
  change (enc (st Q v z.point)).length ≤ W.atN ((enc (st Q v ⟨0,0⟩)).length+depth Q)
  simp only [st, len_pair, W, P.atN, depth, cutoff] at *
  omega

def inverse : Op In ℚ :=
  let run := loop init ticks step (fun p i => step.val^[i] (st p.1.n p.2 ⟨0,0⟩)) W
    (fun p => start p)
    (fun p i _ => (Function.iterate_succ_apply' ..).symm)
    (fun p i h => by
      obtain ⟨⟨Q⟩, v⟩ := p
      have e : ticks.val (N.mk Q, v) = depth Q := ticks_val _
      rw [e] at h ⊢
      exact room Q v i h)
  run.R.R.R.L

theorem inverse_val (Q : ℕ) (v : ℚ) :
    inverse.val (N.mk Q, v) =
      (search (value Q) v (tol Q) (cutoff Q) 0 0 (depth Q)).point.value := by
  change (step.val^[ticks.val (N.mk Q, v)] (st Q v ⟨0,0⟩)).2.2.2.1 = _
  rw [ticks_val, trace]
  rfl

private theorem narrow (Q : ℕ) (hQ : 0 < Q) : radius (cutoff Q) (depth Q) ≤ 1/(8*(Q:ℝ)) := by
  let b := Q.size
  have h : Q < 2^b := Nat.lt_size_self _
  have u : b+2 ≤ 2^(b+2) := Nat.lt_two_pow_self.le
  have bound : 8*Q*(b+2) ≤ 2^(2*b+6) := calc
    _ ≤ 8*2^b*2^(b+2) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 h.le) u
    _ ≤ 2^(2*b+6) := by
      rw [show 2*b+6=b+(b+2)+4 by omega,pow_add (2:ℕ) (b+(b+2)) 4,pow_add (2:ℕ) b (b+2)]
      nlinarith
  unfold radius
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul, mul_comm]
  change 8*(Q:ℝ)*((b+2:ℕ):ℝ) ≤ (2:ℝ)^(2*b+6)
  exact_mod_cast bound

theorem inverse_error {Q : ℕ} (hQ : 0 < Q) {v : ℚ} (lo : 1/(8*(Q:ℚ)) ≤ v)
    (hi : v ≤ 1-1/(8*(Q:ℚ))) :
    |phi (inverse.val (N.mk Q, v)) - v| ≤ 3/(16*(Q:ℝ)) := by
  rw [inverse_val]
  let b := Q.size
  have hb : 0 < b := by
    have h := Nat.lt_size_self Q
    change Q < 2^b at h
    by_contra! z
    simp [show b = 0 by omega] at h
    omega
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have ts := bracket b hb
  have length : (Q:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast (Nat.lt_size_self Q).le
  have smallTail : 1/(8*(2:ℝ)^b) ≤ 1/(8*(Q:ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have start : (cutoff Q:ℝ) = (b:ℝ)+2 := by simp [cutoff, b]
  have x0 : x 0 0 = 0 := by simp [x, NormalSearch.Dyadic.value]
  have rad0 : radius (cutoff Q) 0 = (cutoff Q:ℝ) := by simp [radius]
  have lo' : 1/(8*(Q:ℝ)) ≤ (v:ℝ) := by
    have h : ((1/(8*(Q:ℚ)) : ℚ) : ℝ) ≤ ((v:ℚ):ℝ) := Rat.cast_le.mpr lo
    push_cast at h
    linarith
  have hi' : (v:ℝ) ≤ 1-1/(8*(Q:ℝ)) := by
    have h : ((v:ℚ):ℝ) ≤ ((1-1/(8*(Q:ℚ)) : ℚ) : ℝ) := Rat.cast_le.mpr hi
    push_cast at h
    linarith
  have tolR : ((tol Q : ℚ) : ℝ) = 1/(8*(Q:ℝ)) := by simp [tol]
  have approx := accuracy phi (value Q) v (tol Q) (1/(16*(Q:ℝ)))
    (by rw [tolR]; exact one_div_le_one_div_of_le (by positivity) (by linarith)) (cutoff Q)
    (fun r _ => error hQ r) lipschitz 0 0 (depth Q)
    (by rw [x0, rad0, abs_zero, zero_add])
    (by rw [x0, rad0, zero_sub, start]; exact ts.1.trans (smallTail.trans lo'))
    (by rw [x0, rad0, zero_add, start]; linarith only [ts.2, smallTail, hi'])
    (by
      rw [Nat.zero_add, tolR]
      exact (narrow Q hQ).trans (le_add_of_nonneg_right (by positivity)))
  rw [tolR] at approx
  calc _ ≤ 1/(8*(Q:ℝ)) + 1/(16*(Q:ℝ)) := approx
    _ = 3/(16*(Q:ℝ)) := by field_simp; ring

theorem reduced (d : NormalSearch.Dyadic) :
    d.value.num.natAbs ≤ d.num.natAbs ∧ d.value.den ≤ 2^d.level := by
  have pos : (0:ℤ) < 2^d.level := by positivity
  have e : d.value = Rat.divInt d.num ((2:ℤ)^d.level) := by
    rw [Rat.divInt_eq_div]
    simp [NormalSearch.Dyadic.value]
  rw [e]
  constructor
  · by_cases h : d.num = 0
    · simp [h]
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ pos.ne') h
  · have := Int.le_of_dvd pos (Rat.den_dvd d.num ((2:ℤ)^d.level))
    exact_mod_cast this

theorem search_bits (A : ℚ → ℚ) (Q : ℕ) (v τ : ℚ) :
    let r := (search A v τ (cutoff Q) 0 0 (depth Q)).point.value
    r.num.natAbs.size ≤ 3*Q.size+8 ∧ r.den.size ≤ 2*Q.size+7 := by
  let z := (search A v τ (cutoff Q) 0 0 (depth Q)).point
  obtain ⟨_, lev, fits⟩ := budget A v τ (cutoff Q) 0 0 (depth Q) (by simp)
  change z.level ≤ 0+depth Q at lev
  change |z.num|+(cutoff Q:ℤ) ≤ (cutoff Q:ℤ)*2^z.level at fits
  obtain ⟨hn, hd⟩ := reduced z
  have ab : z.num.natAbs ≤ cutoff Q*2^z.level := by
    exact_mod_cast (show (z.num.natAbs:ℤ) ≤ (cutoff Q:ℤ)*2^z.level by
      rw [Int.natCast_natAbs]; linarith)
  have lt := (hn.trans ab).trans_lt (Nat.mul_lt_mul_of_pos_right
    (show cutoff Q < 2^(cutoff Q) from Nat.lt_two_pow_self) (by positivity : 0 < 2^z.level))
  rw [← pow_add] at lt
  change z.value.num.natAbs.size ≤ 3*Q.size+8 ∧ z.value.den.size ≤ 2*Q.size+7
  constructor
  · apply Nat.size_le.mpr (lt.trans_le (Nat.pow_le_pow_right (by decide) _))
    unfold cutoff
    unfold depth at lev
    omega
  · have up : z.value.den < 2^(z.level+1) :=
      hd.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    apply Nat.size_le.mpr (up.trans_le (Nat.pow_le_pow_right (by decide) _))
    unfold depth at lev
    omega

theorem inverse_bits (Q : ℕ) (v : ℚ) :
    (inverse.val (N.mk Q, v)).num.natAbs.size ≤ 3*Q.size+8 ∧
      (inverse.val (N.mk Q, v)).den.size ≤ 2*Q.size+7 := by
  rw [inverse_val]
  exact search_bits (value Q) Q v (tol Q)

theorem inverse_halts : ∃ (R : Routine) (C d : ℕ), ∀ (Q : ℕ) (v : ℚ),
    GridTheorem.Halted R (enc (N.mk Q, v))
      (C*(Q.size+v.num.natAbs.size+v.den.size+1)^d) (enc (inverse.val (N.mk Q, v))) := by
  obtain ⟨C, d, time⟩ := CellHalting.polynomial_steps inverse.tm
  refine ⟨CellHalting.routine inverse.tm, C*5^d, d, fun Q v => ?_⟩
  obtain ⟨n, last, hn, path, halt, out⟩ := time (enc (N.mk Q, v)) []
  refine ⟨n, last, ?_, path, halt, out.trans (inverse.run _)⟩
  calc n ≤ C*((enc (N.mk Q, v)).length+([]:Word).length+1)^d := hn
    _ ≤ C*(5*(Q.size+v.num.natAbs.size+v.den.size+1))^d := by
        gcongr
        simpa only [List.length_nil, Nat.add_zero] using input_le Q v
    _ = C*5^d*(Q.size+v.num.natAbs.size+v.den.size+1)^d := by rw [mul_pow, Nat.mul_assoc]

end MostLikelyDelaunay.QuantileSearch
