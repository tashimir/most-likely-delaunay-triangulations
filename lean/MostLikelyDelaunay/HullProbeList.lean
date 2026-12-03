-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTargetsGrid
import MostLikelyDelaunay.HullMachineFold
import MostLikelyDelaunay.BinaryDivision

namespace MostLikelyDelaunay.HullProbeList
open LayoutCode RationalMachine SamplerLoop HullMachineFold FaceCost
open RationalClearanceBits (bounded divide)
open BinaryOps (N injectN)
open SiteRead (fraction)
open HullTargetsPoly (Poly evQ antiFrom anti series expSeries dyadic)
open HullTargetsPoly renaming add → padd, mul → pmul, scale → pscale
open scoped BigOperators

theorem headD_drop (xs : List ℚ) (i : ℕ) : (xs.drop i).headD 0 = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => simp

def coeffOp : Op (ℕ×List ℚ) ℚ := LayoutLists.nthD 0

theorem coeffOp_val (i : ℕ) (xs : List ℚ) : coeffOp.val (i,xs) = xs.getD i 0 := headD_drop xs i

theorem getElem_getD (l : List ℚ) (k : ℕ) (h : k < l.length) : l[k] = l.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem list_sum_range (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

def maxN : Op (ℕ×ℕ) ℕ := LayoutLists.choose LayoutLists.le snd fst

theorem maxN_val (a b : ℕ) : maxN.val (a,b) = max a b := by
  change (if decide (a≤b) then b else a) = max a b
  rw [max_def]
  by_cases h : a≤b <;> simp [h]

def scaleOp : Op (ℚ×List ℚ) (List ℚ) := (mul fst snd).mapE

theorem scale_eq (c : ℚ) (p : Poly) : pscale c p = p.map (fun a => c*a) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [HullTargetsPoly.scale, ih, List.map_cons]

theorem scaleOp_val (c : ℚ) (p : Poly) : scaleOp.val (c,p) = pscale c p := by
  rw [scale_eq]
  rfl

theorem getD_scale (c : ℚ) (p : Poly) (k : ℕ) : (pscale c p).getD k 0 = c * p.getD k 0 := by
  induction p generalizing k with
  | nil => simp [HullTargetsPoly.scale]
  | cons a p ih =>
    cases k with
    | zero => simp [HullTargetsPoly.scale]
    | succ k =>
      simp only [HullTargetsPoly.scale, List.getD_cons_succ]
      exact ih k

theorem getD_add (p q : Poly) (k : ℕ) : (padd p q).getD k 0 = p.getD k 0 + q.getD k 0 := by
  induction p generalizing q k with
  | nil => simp [HullTargetsPoly.add]
  | cons a p ih =>
    cases q with
    | nil => simp [HullTargetsPoly.add]
    | cons b q =>
      cases k with
      | zero => simp [HullTargetsPoly.add]
      | succ k =>
        simp only [HullTargetsPoly.add, List.getD_cons_succ]
        exact ih q k

theorem add_eq (p q : Poly) :
    padd p q = (List.range (max p.length q.length)).map fun k => p.getD k 0 + q.getD k 0 := by
  apply List.ext_getElem
  · simp [HullTargetsGrid.length_add]
  · intro k h1 _
    rw [getElem_getD _ k h1, getD_add]
    simp

def addOp : Op (List ℚ×List ℚ) (List ℚ) :=
  let n : Op (List ℚ×List ℚ) ℕ := ((fst.comp length).pair (snd.comp length)).comp maxN
  let entry : Op ((List ℚ×List ℚ)×ℕ) ℚ :=
    add ((snd.pair fst.L).comp coeffOp) ((snd.pair fst.R).comp coeffOp)
  (var.pair (n.comp LayoutFrameTools.range)).comp entry.mapE

theorem addOp_val (p q : Poly) : addOp.val (p,q) = padd p q := by
  rw [add_eq]
  change (List.range (maxN.val (p.length,q.length))).map
    (fun k => coeffOp.val (k,p) + coeffOp.val (k,q)) = _
  rw [maxN_val]
  simp only [coeffOp_val]

def conv (p q : Poly) (k : ℕ) : ℚ := ∑ i ∈ Finset.range (k+1), p.getD i 0 * q.getD (k-i) 0

theorem getD_mul (p q : Poly) (k : ℕ) : (pmul p q).getD k 0 = conv p q k := by
  induction p generalizing k with
  | nil => simp [HullTargetsPoly.mul, conv]
  | cons a p ih =>
    simp only [HullTargetsPoly.mul, getD_add, getD_scale]
    cases k with
    | zero => simp [conv]
    | succ k =>
      rw [List.getD_cons_succ, ih]
      unfold conv
      rw [Finset.sum_range_succ' (fun i => (a::p).getD i 0 * q.getD (k+1-i) 0)]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.sub_zero, Nat.add_sub_add_right]
      ring

def mulLen (p q : Poly) : ℕ := if p.length = 0 then 0 else p.length - 1 + max q.length 1

theorem length_mul_eq (p q : Poly) : (pmul p q).length = mulLen p q := by
  induction p with
  | nil => simp [HullTargetsPoly.mul, mulLen]
  | cons a p ih =>
    have h : (pmul (a::p) q).length = max q.length ((pmul p q).length + 1) := by
      simp only [HullTargetsPoly.mul, HullTargetsGrid.length_add,
        HullTargetsGrid.length_scale, List.length_cons]
    rw [h, ih]
    have e : mulLen (a::p) q = p.length + max q.length 1 := by simp [mulLen]
    rw [e]
    by_cases h0 : p.length = 0
    · have h1 : mulLen p q = 0 := by simp [mulLen, h0]
      rw [h1, h0]
      simp
    · have h1 : mulLen p q = p.length - 1 + max q.length 1 := by simp [mulLen, h0]
      rw [h1]
      have hM : q.length ≤ max q.length 1 := le_max_left _ _
      generalize max q.length 1 = M at hM ⊢
      rw [max_eq_right (by omega)]
      omega

theorem mul_eq (p q : Poly) : pmul p q = (List.range (mulLen p q)).map (conv p q) := by
  apply List.ext_getElem
  · simp [length_mul_eq]
  · intro k h1 _
    rw [getElem_getD _ k h1, getD_mul]
    simp

def mulLenOp : Op (List ℚ×List ℚ) ℕ :=
  let lp : Op (List ℚ×List ℚ) ℕ := fst.comp length
  let lq : Op (List ℚ×List ℚ) ℕ := snd.comp length
  Op.test injectNat lp (konst 0) (konst 0)
    (((lp.pair (konst 1)).comp LayoutLists.sub).add ((lq.pair (konst 1)).comp maxN))

theorem mulLenOp_val (p q : Poly) : mulLenOp.val (p,q) = mulLen p q := by
  change (if p.length = 0 then 0 else p.length - 1 + maxN.val (q.length,1)) = _
  rw [maxN_val]
  rfl

def convOp : Op ((List ℚ×List ℚ)×ℕ) ℚ :=
  let item : Op (((List ℚ×List ℚ)×ℕ)×ℕ) ℚ :=
    mul ((snd.pair fst.L.L).comp coeffOp)
      ((((fst.R.pair snd).comp LayoutLists.sub).pair fst.L.R).comp coeffOp)
  (var.pair ((snd.add (konst 1)).comp LayoutFrameTools.range)).comp (sumWith item)

theorem convOp_val (p q : Poly) (k : ℕ) : convOp.val ((p,q),k) = conv p q k := by
  change ((List.range (k+1)).map fun i => coeffOp.val (i,p) * coeffOp.val (k-i,q)).sum = _
  simp only [coeffOp_val]
  rw [list_sum_range]
  rfl

def mulOp : Op (List ℚ×List ℚ) (List ℚ) :=
  (var.pair (mulLenOp.comp LayoutFrameTools.range)).comp convOp.mapE

theorem mulOp_val (p q : Poly) : mulOp.val (p,q) = pmul p q := by
  rw [mul_eq]
  change (List.range (mulLenOp.val (p,q))).map (fun k => convOp.val ((p,q),k)) = _
  rw [mulLenOp_val]
  simp only [convOp_val]

theorem getD_antiFrom (p : Poly) (k i : ℕ) :
    (antiFrom k p).getD i 0 = p.getD i 0 / ((k+i+1 : ℕ) : ℚ) := by
  induction p generalizing k i with
  | nil => simp [antiFrom]
  | cons c p ih =>
    cases i with
    | zero => simp [antiFrom]
    | succ i =>
      simp only [antiFrom, List.getD_cons_succ, ih]
      rw [show k+1+i+1 = k+(i+1)+1 by omega]

theorem anti_eq (p : Poly) :
    anti p = 0 :: (List.range p.length).map fun i => p.getD i 0 / ((i+1 : ℕ) : ℚ) := by
  rw [anti]
  congr 1
  apply List.ext_getElem
  · simp [HullTargetsGrid.length_antiFrom]
  · intro k h1 _
    rw [getElem_getD _ k h1, getD_antiFrom]
    simp

def antiOp : Op (List ℚ) (List ℚ) :=
  let item : Op (List ℚ×ℕ) ℚ :=
    divQ ((snd.pair fst).comp coeffOp) ((snd.add (konst 1)).comp rational)
  ((konst (0:ℚ)).pair ((var.pair (length.comp LayoutFrameTools.range)).comp item.mapE)).comp
    cons

theorem antiOp_val (p : Poly) : antiOp.val p = anti p := by
  rw [anti_eq]
  change 0 :: (List.range p.length).map (fun i => coeffOp.val (i,p) / ((i+1 : ℕ) : ℚ)) = _
  simp only [coeffOp_val]

theorem evQ_eq (p : Poly) (x : ℚ) :
    evQ p x = ∑ i ∈ Finset.range p.length, p.getD i 0 * x^i := by
  induction p with
  | nil => simp [evQ]
  | cons c p ih =>
    rw [evQ, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

def evOp : Op (List ℚ×ℚ) ℚ :=
  let item : Op ((List ℚ×ℚ)×ℕ) ℚ := mul ((snd.pair fst.L).comp coeffOp) ((fst.R.pair snd).comp powQ)
  (var.pair ((fst.comp length).comp LayoutFrameTools.range)).comp (sumWith item)

theorem evOp_val (p : Poly) (x : ℚ) : evOp.val (p,x) = evQ p x := by
  rw [evQ_eq, ← list_sum_range]
  change ((List.range p.length).map fun i => coeffOp.val (i,p) * powQ.val (x,i)).sum = _
  simp only [coeffOp_val, powQ_val]

theorem series_eq (f : ℕ → ℚ) (n : ℕ) : series f n = (List.range n).map f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [series, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

theorem fact_bits (i : ℕ) : bounded (1/(i.factorial:ℚ)) (i*i) := by
  have le : i.factorial≤2^(i*i) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le i)
  have h:=divide (show bounded (1:ℚ) 0 by unfold bounded RationalClearance.height;decide)
    (PlacementCostExpr.nat_bounded le)
  simpa using h

private def factInit : Op ℕ (ℕ×ℚ) := (konst 0).pair (konst 1)
private def factStep : Op (ℕ×ℚ) (ℕ×ℚ) :=
  (fst.add (konst 1)).pair (divQ snd ((fst.add (konst 1)).comp rational))

def factW : P := .times (.k 9) (.times (.plus .var (.k 1)) (.plus .var (.k 1)))

private theorem fact_small (n i : ℕ) (hi : i ≤ n) :
    (enc (i, 1/(i.factorial:ℚ))).length ≤ factW.atN ((enc (factInit.val n)).length + n) := by
  have hb := enc_bounded (fact_bits i)
  rw [len_pair, len_nat]
  simp only [factW, P.atN]
  have hX : i ≤ (enc (factInit.val n)).length + n := by omega
  generalize (enc (factInit.val n)).length + n = X at hX ⊢
  nlinarith

def invFactOp : Op ℕ ℚ :=
  (loop factInit var factStep (fun _ i => (i, 1/(i.factorial:ℚ))) factW
    (fun _ => by
      change ((0:ℕ), 1/((0:ℕ).factorial:ℚ)) = ((0:ℕ), (1:ℚ))
      simp)
    (fun _ i _ => by
      change (i+1, 1/(i.factorial:ℚ)/((i+1:ℕ):ℚ)) = (i+1, 1/((i+1).factorial:ℚ))
      rw [Nat.factorial_succ]
      congr 1
      rw [Nat.cast_mul, div_div, mul_comm])
    (fun n i h => fact_small n i h)).R

theorem invFactOp_val (i : ℕ) : invFactOp.val i = 1/(i.factorial:ℚ) := rfl

def expSeriesOp : Op ℕ (List ℚ) :=
  ((var.add (konst 1)).comp LayoutFrameTools.range).comp (LayoutLists.OpMap invFactOp)

theorem expSeriesOp_val (D : ℕ) : expSeriesOp.val D = expSeries D := by
  rw [expSeries, series_eq]
  rfl

private def natQ : Op N ℚ := lift ((var.pair (konst (N.mk 0))).pair (konst (N.mk 1)))
    (fun z : N => (z.n:ℚ)) (by intro z; exact ⟨Nat.one_ne_zero, by change ((z.n:ℚ)-0)/1=_; simp⟩)

def floorOp : Op ℚ ℚ :=
  let pos : Op ℚ N := physical.L.L
  let ng : Op ℚ N := physical.L.R
  let den : Op ℚ N := physical.R
  let down : Op ℚ ℚ := ((pos.pair den).comp BinaryDivision.quotient).comp natQ
  let dm1 : Op ℚ N := (den.pair (konst (N.mk 1))).comp BinaryDivision.difference
  let up : Op ℚ ℚ :=
    ((((ng.pair dm1).comp BinaryOps.plus).pair den).comp BinaryDivision.quotient).comp natQ
  Op.test injectN ng (konst (N.mk 0)) down (neg up)

theorem floor_nat (n d : ℕ) (hd : 0 < d) : ⌊((n:ℚ)/d)⌋ = ((n/d : ℕ) : ℤ) := by
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have e : ((n/d : ℕ):ℚ) * d + ((n%d : ℕ):ℚ) = n := by
    have h := Nat.div_add_mod n d
    rw [Nat.mul_comm] at h
    exact_mod_cast h
  have lt : ((n%d : ℕ):ℚ) < d := by exact_mod_cast Nat.mod_lt n hd
  have ge : (0:ℚ) ≤ ((n%d : ℕ):ℚ) := Nat.cast_nonneg _
  rw [Int.floor_eq_iff]
  simp only [Int.cast_natCast]
  constructor
  · rw [le_div_iff₀ hd']
    linarith
  · rw [div_lt_iff₀ hd', add_mul, one_mul]
    linarith

theorem floor_neg_nat (n d : ℕ) (hd : 0 < d) :
    ⌊(-(n:ℚ)/d)⌋ = -(((n + (d-1))/d : ℕ) : ℤ) := by
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have h1 := Nat.div_add_mod (n + (d-1)) d
  have h2 := Nat.mod_lt (n + (d-1)) hd
  generalize (n + (d-1))/d = c at h1 ⊢
  generalize (n + (d-1)) % d = r at h1 h2
  have k1 : n ≤ c * d := by
    rw [Nat.mul_comm]
    generalize d * c = X at h1 ⊢
    omega
  have k2 : c * d < n + d := by
    rw [Nat.mul_comm]
    generalize d * c = X at h1 ⊢
    omega
  have k1' : (n:ℚ) ≤ c * d := by exact_mod_cast k1
  have k2' : (c:ℚ) * d < n + d := by exact_mod_cast k2
  rw [Int.floor_eq_iff]
  simp only [Int.cast_neg, Int.cast_natCast]
  have a1 : (n:ℚ)/d ≤ c := by rw [div_le_iff₀ hd']; exact k1'
  have a2 : (c:ℚ) - 1 < n/d := by rw [lt_div_iff₀ hd', sub_mul, one_mul]; linarith
  rw [neg_div]
  constructor <;> linarith

theorem sign_split (r : ℚ) : (fraction r).1.1.n = 0 ∨ (fraction r).1.2.n = 0 := by
  by_cases h : r.num < 0 <;> simp [fraction, h]

theorem floorOp_val (r : ℚ) : floorOp.val r = (⌊r⌋ : ℚ) := by
  have hv : floorOp.val r = if (fraction r).1.2 = N.mk 0 then
      (((fraction r).1.1.n / (fraction r).2.n : ℕ) : ℚ)
      else -((((fraction r).1.2.n + ((fraction r).2.n - 1)) / (fraction r).2.n : ℕ) : ℚ) := rfl
  have sp := sign_split r
  obtain ⟨pr, vr⟩ := SiteRead.reads r
  unfold SiteFractions.val at vr
  unfold SiteFractions.proper at pr
  rw [hv]
  generalize fraction r = f at sp pr vr ⊢
  obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨d⟩⟩ := f
  dsimp only at sp pr vr ⊢
  subst vr
  have hd : 0 < d := Nat.pos_of_ne_zero pr
  split_ifs with hc
  · have hb : b = 0 := congrArg N.n hc
    subst hb
    rw [Nat.cast_zero, sub_zero, floor_nat a d hd, Int.cast_natCast]
  · have hb : b ≠ 0 := fun h => hc (by rw [h])
    have ha : a = 0 := sp.resolve_right hb
    subst ha
    rw [Nat.cast_zero, zero_sub, floor_neg_nat b d hd, Int.cast_neg, Int.cast_natCast]

def dyadicOp : Op (ℚ×ℕ) ℚ :=
  let p : Op (ℚ×ℕ) ℚ := ((konst (2:ℚ)).pair snd).comp powQ
  divQ ((mul fst p).comp floorOp) p

theorem dyadicOp_val (x : ℚ) (n : ℕ) : dyadicOp.val (x,n) = dyadic x n := by
  change floorOp.val (x * 2^n) / 2^n = _
  rw [floorOp_val]
  rfl

end MostLikelyDelaunay.HullProbeList
