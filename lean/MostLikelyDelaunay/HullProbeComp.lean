-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullProbeList

namespace MostLikelyDelaunay.HullProbeComp
open LayoutCode RationalMachine SamplerLoop HullMachineFold FaceCost
open HullProbeList HullTargetsGrid
open RationalClearanceBits (bounded)
open HullTargetsPoly (Poly comp)
open HullTargetsPoly renaming add → padd, mul → pmul

def horner (q acc : Poly) (a : ℚ) : Poly := padd [a] (pmul q acc)

theorem comp_fold (p q : Poly) : (p.reverse).foldl (horner q) [] = comp p q := by
  rw [List.foldl_reverse]
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.foldr_cons, ih]
    rfl

theorem horner_grid {L L' : ℕ} {M Q : ℚ} (hM : 0 ≤ M) (hQ : 0 ≤ Q) {q acc : Poly} {a : ℚ}
    (hq : Grid L' Q q) (hacc : Grid L M acc) (ha : Fine L M a) :
    Grid (L' * L) (M * (q.length * Q + 1)) (horner q acc a) := by
  have h1 : Grid (L' * L) (q.length * (Q * M)) (pmul q acc) := grid_mul hQ hM hacc hq
  have h2 : Grid (L' * L) M [a] := by
    rw [grid_cons]
    exact ⟨ha.mono (dvd_mul_left L L') le_rfl, grid_nil _ _⟩
  have h3 := grid_add hM (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hQ hM)) h2 h1
  refine h3.mono dvd_rfl (le_of_eq ?_)
  ring

theorem fold_grid {L' : ℕ} {Q : ℚ} (hQ : 0 ≤ Q) {q : Poly} (hq : Grid L' Q q) (pre : List ℚ) :
    ∀ {L : ℕ} {M : ℚ} (acc : Poly), 0 ≤ M → (∀ a ∈ pre, Fine L M a) → Grid L M acc →
      Grid (L * L'^pre.length) (M * (q.length * Q + 1)^pre.length) (pre.foldl (horner q) acc) := by
  induction pre with
  | nil =>
    intro L M acc _ _ hacc
    simpa using hacc
  | cons a pre ih =>
    intro L M acc hM hpre hacc
    have r1 : (1:ℚ) ≤ q.length * Q + 1 := by
      linarith [mul_nonneg (Nat.cast_nonneg q.length) hQ]
    have step := horner_grid hM hQ hq hacc (hpre a List.mem_cons_self)
    have rest : ∀ b ∈ pre, Fine (L' * L) (M * (q.length * Q + 1)) b := fun b hb =>
      (hpre b (List.mem_cons_of_mem _ hb)).mono (dvd_mul_left L L') (le_mul_of_one_le_right hM r1)
    have h := ih (horner q acc a) (mul_nonneg hM (by linarith)) rest step
    rw [List.foldl_cons, List.length_cons]
    refine h.mono ⟨1, by ring⟩ (le_of_eq (by ring))

theorem fold_length (q : Poly) (pre : List ℚ) (acc : Poly) :
    (pre.foldl (horner q) acc).length ≤ acc.length + pre.length * (q.length + 1) := by
  induction pre generalizing acc with
  | nil => simp
  | cons a pre ih =>
    rw [List.foldl_cons, List.length_cons]
    have h1 := ih (horner q acc a)
    have h2 : (horner q acc a).length ≤ acc.length + (q.length + 1) := by
      unfold horner
      rw [length_add]
      have := length_mul q acc
      simp only [List.length_cons, List.length_nil]
      exact max_le (by omega) (by omega)
    have e : (pre.length + 1) * (q.length + 1) = pre.length * (q.length + 1) + (q.length + 1) := by
      ring
    rw [e]
    generalize pre.length * (q.length + 1) = X at h1 ⊢
    omega

def denProd (p : List ℚ) : ℕ := (p.map Rat.den).prod

theorem fine_enc (c : ℚ) : Fine c.den (2^(enc c).length) c := by
  refine ⟨⟨c.num, Rat.mul_den_eq_num c⟩, ?_⟩
  have hnum : |(c.num:ℚ)| ≤ 2^(enc c).length := by
    have h : c.num.natAbs ≤ 2^(enc c).length := (le_max_left _ _).trans (bounded_enc c)
    have h' : ((c.num.natAbs : ℤ) : ℚ) ≤ 2^(enc c).length := by exact_mod_cast h
    rwa [← Int.abs_eq_natAbs, Int.cast_abs] at h'
  have hd : (1:ℚ) ≤ c.den := by exact_mod_cast Nat.pos_of_ne_zero c.den_nz
  have e : |c| * c.den = |(c.num:ℚ)| := by
    rw [← Rat.mul_den_eq_num c, abs_mul, abs_of_nonneg (show (0:ℚ) ≤ c.den by positivity)]
  calc |c| ≤ |c| * c.den := le_mul_of_one_le_right (abs_nonneg c) hd
    _ = |(c.num:ℚ)| := e
    _ ≤ 2^(enc c).length := hnum

theorem grid_enc (p : List ℚ) :
    0 < denProd p ∧ denProd p ≤ 2^(enc p).length ∧ Grid (denProd p) (2^(enc p).length) p := by
  induction p with
  | nil =>
    have e : (enc ([]:List ℚ)).length = 0 := rfl
    refine ⟨by simp [denProd], by rw [e]; simp [denProd], grid_nil _ _⟩
  | cons c p ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hl : (enc (c::p)).length = 2*(enc c).length+1+(enc p).length := pack_cons c p
    have hden : c.den ≤ 2^(enc c).length := (le_max_right _ _).trans (bounded_enc c)
    have e : denProd (c::p) = c.den * denProd p := by simp [denProd]
    rw [e, hl]
    refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero c.den_nz) h0, ?_, ?_⟩
    · calc c.den * denProd p ≤ 2^(enc c).length * 2^(enc p).length := Nat.mul_le_mul hden h1
        _ = 2^((enc c).length + (enc p).length) := (pow_add _ _ _).symm
        _ ≤ 2^(2*(enc c).length+1+(enc p).length) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rw [grid_cons]
      have big : (2:ℚ)^(enc c).length ≤ 2^(2*(enc c).length+1+(enc p).length) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have big' : (2:ℚ)^(enc p).length ≤ 2^(2*(enc c).length+1+(enc p).length) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact ⟨(fine_enc c).mono (dvd_mul_right _ _) big, h2.mono (dvd_mul_left _ _) big'⟩

theorem list_size (l : List ℚ) (β : ℕ) (h : ∀ c ∈ l, bounded c β) :
    (enc l).length ≤ l.length * (10*β+17) := by
  induction l with
  | nil => simp [show (enc ([]:List ℚ)).length = 0 from rfl]
  | cons c l ih =>
    have hl : (enc (c::l)).length = 2*(enc c).length+1+(enc l).length := pack_cons c l
    have h1 := enc_bounded (h c List.mem_cons_self)
    have h2 := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    rw [hl, List.length_cons, add_mul, one_mul]
    generalize l.length * (10*β+17) = X at h2 ⊢
    omega

def hornerOp : Op ((List ℚ×List ℚ)×ℚ) (List ℚ×List ℚ) :=
  fst.L.pair ((((snd.pair (konst ([]:List ℚ))).comp cons).pair
    ((fst.L.pair fst.R).comp mulOp)).comp addOp)

theorem hornerOp_val (q acc : Poly) (a : ℚ) : hornerOp.val ((q,acc),a) = (q, horner q acc a) := by
  change (q, addOp.val ([a], mulOp.val (q,acc))) = _
  rw [mulOp_val, addOp_val]
  rfl

theorem fold_val (q : Poly) (pre : List ℚ) (acc : Poly) :
    pre.foldl (fun s b => hornerOp.val (s,b)) (q,acc) = (q, pre.foldl (horner q) acc) := by
  induction pre generalizing acc with
  | nil => rfl
  | cons a pre ih => simp only [List.foldl_cons, hornerOp_val, ih]

def compW : P :=
  .times (.k 400) (.times (.plus .var (.k 1)) (.times (.plus .var (.k 1))
    (.times (.plus .var (.k 1)) (.plus .var (.k 1)))))

theorem comp_small (v : List ℚ×List ℚ) (pre rest : List ℚ) :
    (enc (pre.foldl (fun s b => hornerOp.val (s,b)) v, rest)).length ≤
      compW.atN ((enc (v,pre++rest)).length + (pre++rest).length) := by
  obtain ⟨q, acc⟩ := v
  rw [fold_val]
  obtain ⟨a0, a1, a2⟩ := grid_enc acc
  obtain ⟨p0, p1, p2⟩ := grid_enc pre
  obtain ⟨q0, q1, q2⟩ := grid_enc q
  have lq := length_le_enc q
  have la := length_le_enc acc

  have hacc : Grid (denProd acc * denProd pre) (2^((enc acc).length+(enc pre).length)) acc :=
    a2.mono (dvd_mul_right _ _) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hpre : ∀ a ∈ pre,
      Fine (denProd acc * denProd pre) (2^((enc acc).length+(enc pre).length)) a :=
    fun a ha => (p2 a ha).mono (dvd_mul_left _ _) (pow_le_pow_right₀ (by norm_num) (by omega))
  have g := fold_grid (by positivity) q2 pre acc (by positivity) hpre hacc

  have La : denProd acc * denProd pre * denProd q ^ pre.length ≤
      2^((enc acc).length + (enc pre).length + (enc q).length * pre.length) := by
    calc denProd acc * denProd pre * denProd q ^ pre.length ≤
        2^(enc acc).length * 2^(enc pre).length * (2^(enc q).length)^pre.length :=
          Nat.mul_le_mul (Nat.mul_le_mul a1 p1) (Nat.pow_le_pow_left q1 _)
      _ = _ := by rw [← pow_add, ← pow_mul, ← pow_add]
  have base : (q.length:ℚ) * 2^(enc q).length + 1 ≤ 2^(2*(enc q).length+1) := by
    have h1 : (q.length:ℚ) ≤ 2^(enc q).length := by
      exact_mod_cast lq.trans (Nat.lt_two_pow_self).le
    have h2 : (1:ℚ) ≤ 2^(enc q).length := one_le_pow₀ (by norm_num)
    have h3 : (q.length:ℚ) * 2^(enc q).length ≤ 2^(enc q).length * 2^(enc q).length :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : (1:ℚ) ≤ 2^(enc q).length * 2^(enc q).length := one_le_mul_of_one_le_of_one_le h2 h2
    have e : (2:ℚ)^(2*(enc q).length+1) = 2 * (2^(enc q).length * 2^(enc q).length) := by ring
    rw [e]
    linarith
  have Mb : (2:ℚ)^((enc acc).length+(enc pre).length) *
      ((q.length:ℚ) * 2^(enc q).length + 1)^pre.length ≤
      2^((enc acc).length+(enc pre).length+(2*(enc q).length+1)*pre.length) := by
    calc _ ≤ (2:ℚ)^((enc acc).length+(enc pre).length) * ((2:ℚ)^(2*(enc q).length+1))^pre.length :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) base _) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]
  have hL : 0 < denProd acc * denProd pre * denProd q ^ pre.length :=
    Nat.mul_pos (Nat.mul_pos a0 p0) (pow_pos q0 _)
  have bits : ∀ c ∈ pre.foldl (horner q) acc, bounded c
      (2*((enc acc).length + (enc pre).length + (enc q).length * pre.length) +
        ((enc acc).length+(enc pre).length+(2*(enc q).length+1)*pre.length)) :=
    fun c hc => (g c hc).bounded hL La Mb
  have sz := list_size _ _ bits
  have len := fold_length q pre acc

  have e1 := len_pair (q,acc) (pre++rest)
  have e2 := len_pair q acc
  have e3 := list_len pre rest
  have e4 : (pre++rest).length = pre.length + rest.length := List.length_append
  have e5 := len_pair (q, pre.foldl (horner q) acc) rest
  have e6 := len_pair q (pre.foldl (horner q) acc)
  obtain ⟨X, hX⟩ : ∃ X, X = (enc ((q,acc),pre++rest)).length + (pre++rest).length := ⟨_, rfl⟩
  rw [← hX]
  simp only [compW, P.atN]
  have hNq : (enc q).length ≤ X := by omega
  have hj : pre.length ≤ X := by omega
  have hr : (enc rest).length ≤ X := by omega
  have h0p : (enc acc).length + (enc pre).length ≤ X := by omega
  have hqj : (enc q).length * pre.length ≤ X * X := Nat.mul_le_mul hNq hj
  have hβ : 10*(2*((enc acc).length + (enc pre).length + (enc q).length * pre.length) +
        ((enc acc).length+(enc pre).length+(2*(enc q).length+1)*pre.length))+17 ≤
      57*((X+1)*(X+1)) := by
    have e7 : (2*(enc q).length+1)*pre.length = 2*((enc q).length*pre.length) + pre.length := by
      ring
    have e8 : (X+1)*(X+1) = X*X + 2*X + 1 := by ring
    rw [e7, e8]
    omega
  have hlen : (pre.foldl (horner q) acc).length ≤ (X+1)*(X+1) := by
    have h1 : pre.length * (q.length+1) ≤ X * (X+1) := Nat.mul_le_mul hj (by omega)
    have e8 : (X+1)*(X+1) = X*(X+1) + X + 1 := by ring
    rw [e8]
    omega
  have hF : (enc (pre.foldl (horner q) acc)).length ≤ 57*((X+1)*((X+1)*((X+1)*(X+1)))) :=
    calc _ ≤ _ := sz
      _ ≤ ((X+1)*(X+1)) * (57*((X+1)*(X+1))) := Nat.mul_le_mul hlen hβ
      _ = 57*((X+1)*((X+1)*((X+1)*(X+1)))) := by ring
  have hX4 : X+1 ≤ (X+1)*((X+1)*((X+1)*(X+1))) := Nat.le_mul_of_pos_right _ (by positivity)
  rw [e5, e6]
  generalize (X+1)*((X+1)*((X+1)*(X+1))) = Y at hF hX4 ⊢
  omega

def compFold : Op ((List ℚ×List ℚ)×List ℚ) (List ℚ×List ℚ) := foldOp hornerOp compW comp_small

def compOp : Op (List ℚ×List ℚ) (List ℚ) :=
  (((snd.pair (konst ([]:List ℚ))).pair (fst.comp rev)).comp compFold).R

theorem compOp_val (p q : Poly) : compOp.val (p,q) = comp p q := by
  change ((p.reverse).foldl (fun s b => hornerOp.val (s,b)) (q,[])).2 = _
  rw [fold_val, comp_fold]

end MostLikelyDelaunay.HullProbeComp
