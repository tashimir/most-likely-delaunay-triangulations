-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTargetsPoly

namespace MostLikelyDelaunay.HullTargetsGrid

open HullTargetsPoly RationalClearanceBits

def Fine (L : ℕ) (M : ℚ) (c : ℚ) : Prop := (∃ z : ℤ, c * L = z) ∧ |c| ≤ M

def Grid (L : ℕ) (M : ℚ) (p : Poly) : Prop := ∀ c ∈ p, Fine L M c

theorem Fine.mono {L L' : ℕ} {M M' c : ℚ} (h : Fine L M c) (hL : L ∣ L') (hM : M ≤ M') :
    Fine L' M' c := by
  obtain ⟨⟨z, hz⟩, hc⟩ := h
  obtain ⟨k, rfl⟩ := hL
  refine ⟨⟨z * k, ?_⟩, hc.trans hM⟩
  push_cast
  rw [← hz]
  ring

theorem Fine.add {L : ℕ} {M M' a b : ℚ} (ha : Fine L M a) (hb : Fine L M' b) :
    Fine L (M + M') (a + b) := by
  obtain ⟨⟨z, hz⟩, h1⟩ := ha
  obtain ⟨⟨w, hw⟩, h2⟩ := hb
  refine ⟨⟨z + w, ?_⟩, (abs_add_le a b).trans (add_le_add h1 h2)⟩
  push_cast
  rw [← hz, ← hw]
  ring

theorem Fine.sub {L : ℕ} {M M' a b : ℚ} (ha : Fine L M a) (hb : Fine L M' b) :
    Fine L (M + M') (a - b) := by
  obtain ⟨⟨z, hz⟩, h1⟩ := ha
  obtain ⟨⟨w, hw⟩, h2⟩ := hb
  refine ⟨⟨z - w, ?_⟩, (abs_sub a b).trans (add_le_add h1 h2)⟩
  push_cast
  rw [← hz, ← hw]
  ring

theorem Fine.mul {L L' : ℕ} {M M' a b : ℚ} (ha : Fine L M a) (hb : Fine L' M' b) :
    Fine (L * L') (M * M') (a * b) := by
  obtain ⟨⟨z, hz⟩, h1⟩ := ha
  obtain ⟨⟨w, hw⟩, h2⟩ := hb
  refine ⟨⟨z * w, ?_⟩, ?_⟩
  · push_cast
    rw [← hz, ← hw]
    ring
  · rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem fine_zero (L : ℕ) {M : ℚ} (hM : 0 ≤ M) : Fine L M 0 :=
  ⟨⟨0, by simp⟩, by simpa using hM⟩

theorem fine_int (z : ℤ) {M : ℚ} (h : |(z:ℚ)| ≤ M) : Fine 1 M z := ⟨⟨z, by simp⟩, h⟩

theorem fine_sum {L : ℕ} {M : ℚ} (f : ℕ → ℚ) (n : ℕ) (h : ∀ i < n, Fine L M (f i)) :
    Fine L (n * M) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simpa using fine_zero L (le_refl (0:ℚ))
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    refine (a.add b).mono dvd_rfl (le_of_eq ?_)
    push_cast
    ring

theorem Fine.bounded {L : ℕ} {M c : ℚ} (h : Fine L M c) (hL : 0 < L) {a b : ℕ}
    (La : L ≤ 2^a) (Mb : M ≤ 2^b) : RationalClearanceBits.bounded c (2*a + b) := by
  obtain ⟨⟨z, hz⟩, hc⟩ := h
  have Lq : (0:ℚ) < L := by exact_mod_cast hL
  have La' : (L:ℚ) ≤ 2^a := by exact_mod_cast La
  have cz : c = (z:ℚ) / L := by
    rw [← hz]
    field_simp
  have zq : |(z:ℚ)| ≤ 2^(a+b) := by
    rw [← hz, abs_mul, abs_of_pos Lq, pow_add]
    nlinarith [abs_nonneg c, mul_le_mul (hc.trans Mb) La' Lq.le (by positivity)]
  have zi : |z| ≤ (2:ℤ)^(a+b) := by exact_mod_cast zq
  have za : z.natAbs ≤ 2^(a+b) := by
    have e := Int.natCast_natAbs z
    have : ((z.natAbs : ℕ) : ℤ) ≤ ((2^(a+b) : ℕ) : ℤ) := by
      rw [e]
      push_cast
      exact zi
    exact_mod_cast this
  have bz : RationalClearanceBits.bounded (z:ℚ) (a+b) := by
    simp only [RationalClearanceBits.bounded, RationalClearance.height, Rat.num_intCast,
      Rat.den_intCast, max_le_iff]
    exact ⟨za, Nat.one_le_two_pow⟩
  have bL : RationalClearanceBits.bounded (L:ℚ) a := PlacementCostExpr.nat_bounded La
  have d := divide bz bL
  rw [cz, show 2*a + b = a + b + a by ring]
  exact d

theorem grid_nil (L : ℕ) (M : ℚ) : Grid L M [] := by simp [Grid]

theorem grid_cons {L : ℕ} {M c : ℚ} {p : Poly} : Grid L M (c :: p) ↔ Fine L M c ∧ Grid L M p := by
  simp [Grid]

theorem Grid.mono {L L' : ℕ} {M M' : ℚ} {p : Poly} (h : Grid L M p) (hL : L ∣ L') (hM : M ≤ M') :
    Grid L' M' p := fun c hc => (h c hc).mono hL hM

theorem grid_add {L : ℕ} {M M' : ℚ} (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    ∀ {p q : Poly}, Grid L M p → Grid L M' q → Grid L (M + M') (add p q)
  | [], q, _, hq => by
    simp only [add]
    exact hq.mono dvd_rfl (by linarith)
  | c :: p, [], hp, _ => by
    simp only [add]
    exact hp.mono dvd_rfl (by linarith)
  | a :: p, b :: q, hp, hq => by
    rw [grid_cons] at hp hq
    simp only [add]
    rw [grid_cons]
    exact ⟨hp.1.add hq.1, grid_add hM hM' hp.2 hq.2⟩

theorem grid_scale {L L' : ℕ} {C M c : ℚ} (hc : Fine L' C c) :
    ∀ {p : Poly}, Grid L M p → Grid (L' * L) (C * M) (scale c p)
  | [], _ => by
    simp only [scale]
    exact grid_nil _ _
  | a :: p, hp => by
    rw [grid_cons] at hp
    simp only [scale]
    rw [grid_cons]
    exact ⟨hc.mul hp.1, grid_scale hc hp.2⟩

theorem grid_mul {L L' : ℕ} {M M' : ℚ} (hM : 0 ≤ M) (hM' : 0 ≤ M') {q : Poly} (hq : Grid L' M' q) :
    ∀ {p : Poly}, Grid L M p → Grid (L * L') (p.length * (M * M')) (mul p q)
  | [], _ => by
    simp only [mul]
    exact grid_nil _ _
  | a :: p, hp => by
    rw [grid_cons] at hp
    simp only [mul, List.length_cons]
    have h1 : Grid (L * L') (M * M') (scale a q) := grid_scale hp.1 hq
    have h2 : Grid (L * L') (p.length * (M * M')) (0 :: mul p q) := by
      rw [grid_cons]
      exact ⟨fine_zero _ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hM hM')), grid_mul hM hM' hq hp.2⟩
    have h3 := grid_add (mul_nonneg hM hM') (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hM hM')) h1 h2
    refine h3.mono dvd_rfl (le_of_eq ?_)
    push_cast
    ring

theorem grid_comp {L L' : ℕ} {M Q : ℚ} (hM : 0 ≤ M) (hQ : 0 ≤ Q) {q : Poly} (hq : Grid L' Q q) :
    ∀ {p : Poly}, Grid L M p →
      Grid (L * L'^p.length) (M * (q.length * Q + 1)^p.length) (comp p q)
  | [], _ => by
    simp only [comp]
    exact grid_nil _ _
  | a :: p, hp => by
    rw [grid_cons] at hp
    simp only [comp, List.length_cons]
    have r1 : (1:ℚ) ≤ q.length * Q + 1 := by linarith [mul_nonneg (Nat.cast_nonneg q.length) hQ]
    have ih := grid_comp hM hQ hq hp.2
    have hn : 0 ≤ M * (q.length * Q + 1)^p.length := mul_nonneg hM (pow_nonneg (by linarith) _)
    have hm := grid_mul hQ hn ih hq
    have hm' : Grid (L * L'^(p.length+1)) (q.length * (Q * (M * (q.length * Q + 1)^p.length)))
        (mul q (comp p q)) := hm.mono (Dvd.intro 1 (by ring)) le_rfl
    have ha : Grid (L * L'^(p.length+1)) M [a] := by
      rw [grid_cons]
      exact ⟨hp.1.mono (dvd_mul_right _ _) le_rfl, grid_nil _ _⟩
    have h3 := grid_add hM (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hQ hn)) ha hm'
    refine h3.mono dvd_rfl ?_
    have h1 : M * 1 ≤ M * (q.length * Q + 1)^p.length :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ r1) hM
    rw [pow_succ]
    nlinarith

theorem grid_antiFrom {L : ℕ} {M : ℚ} :
    ∀ (k : ℕ) {p : Poly}, Grid L M p → Grid (L * (k + p.length).factorial) M (antiFrom k p)
  | _, [], _ => by
    simp only [antiFrom]
    exact grid_nil _ _
  | k, c :: p, hp => by
    rw [grid_cons] at hp
    simp only [antiFrom, List.length_cons]
    rw [grid_cons]
    constructor
    · obtain ⟨⟨z, hz⟩, hc⟩ := hp.1
      obtain ⟨j, hj⟩ : (k+1) ∣ (k + (p.length + 1)).factorial := Nat.dvd_factorial (by omega) (by omega)
      have kq : (0:ℚ) < ((k+1 : ℕ) : ℚ) := by positivity
      refine ⟨⟨z * j, ?_⟩, ?_⟩
      · rw [hj]
        push_cast
        rw [← hz]
        field_simp
      · rw [abs_div, abs_of_pos kq]
        refine (div_le_self (abs_nonneg c) ?_).trans hc
        exact_mod_cast Nat.succ_pos k
    · have h := grid_antiFrom (k+1) hp.2
      rw [show k + 1 + p.length = k + (p.length + 1) by ring] at h
      exact h

theorem grid_anti {L : ℕ} {M : ℚ} (hM : 0 ≤ M) {p : Poly} (hp : Grid L M p) :
    Grid (L * p.length.factorial) M (anti p) := by
  rw [anti, grid_cons]
  refine ⟨fine_zero _ hM, ?_⟩
  have h := grid_antiFrom 0 hp
  rw [Nat.zero_add] at h
  exact h

theorem fine_evQ {L : ℕ} {M X : ℚ} (hM : 0 ≤ M) (hX : 1 ≤ X) {x : ℤ} (hx : |(x:ℚ)| ≤ X) :
    ∀ {p : Poly}, Grid L M p → Fine L (p.length * M * X^p.length) (evQ p x)
  | [], _ => by
    simp only [evQ, List.length_nil, Nat.cast_zero, zero_mul]
    exact fine_zero _ le_rfl
  | c :: p, hp => by
    rw [grid_cons] at hp
    simp only [evQ, List.length_cons]
    have ih := fine_evQ hM hX hx hp.2
    have h2 := (fine_int x hx).mul ih
    have h3 := hp.1.add (h2.mono (by rw [one_mul]) le_rfl)
    refine h3.mono dvd_rfl ?_
    have h4 : M * 1 ≤ M * X^(p.length+1) := mul_le_mul_of_nonneg_left (one_le_pow₀ hX) hM
    push_cast
    rw [pow_succ] at h4 ⊢
    nlinarith

theorem length_add (p q : Poly) : (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp [add, ih, Nat.succ_max_succ]

theorem length_scale (c : ℚ) (p : Poly) : (scale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [scale, ih]

theorem length_mul (p q : Poly) : (mul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    simp only [mul, length_add, length_scale, List.length_cons]
    omega

theorem length_comp (p q : Poly) : (comp p q).length ≤ p.length * q.length + 1 := by
  induction p with
  | nil => simp [comp]
  | cons a p ih =>
    simp only [comp, length_add, List.length_cons, List.length_nil]
    have := length_mul q (comp p q)
    have e : (p.length + 1) * q.length = p.length * q.length + q.length := by ring
    omega

theorem length_antiFrom (k : ℕ) (p : Poly) : (antiFrom k p).length = p.length := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih => simp [antiFrom, ih]

theorem length_anti (p : Poly) : (anti p).length = p.length + 1 := by
  simp [anti, length_antiFrom]

theorem mem_series {f : ℕ → ℚ} {n : ℕ} {c : ℚ} (h : c ∈ series f n) : ∃ j < n, c = f j := by
  induction n generalizing f with
  | zero => simp [series] at h
  | succ n ih =>
    simp only [series, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih h
      exact ⟨j+1, by omega, rfl⟩

theorem length_series (f : ℕ → ℚ) (n : ℕ) : (series f n).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [series, ih]

theorem expSeries_grid (D : ℕ) : Grid D.factorial 1 (expSeries D) := by
  intro c hc
  obtain ⟨j, hj, rfl⟩ := mem_series hc
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial (show j ≤ D by omega)
  have jq : (0:ℚ) < (j.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos j
  refine ⟨⟨k, ?_⟩, ?_⟩
  · rw [hk]
    push_cast
    field_simp
  · rw [abs_of_pos (by positivity), div_le_one jq]
    exact_mod_cast Nat.factorial_pos j

theorem gaussPoly_grid (D : ℕ) :
    Grid (D.factorial * 2^(D+1)) ((5/2)^(D+1)) (gaussPoly D) ∧ (gaussPoly D).length ≤ 3*D+4 := by
  have q0 : Grid 2 (1/2) [0, 0, -1/2] := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact fine_zero _ (by norm_num)
    · exact fine_zero _ (by norm_num)
    · exact ⟨⟨-1, by norm_num⟩, by norm_num⟩
  have len : (expSeries D).length = D + 1 := length_series _ _
  have g := grid_comp (by norm_num) (by norm_num) q0 (expSeries_grid D)
  rw [len] at g
  refine ⟨?_, ?_⟩
  · refine g.mono dvd_rfl (le_of_eq ?_)
    simp only [List.length_cons, List.length_nil]
    norm_num
  · have := length_comp (expSeries D) [0, 0, -1/2]
    rw [len] at this
    simp only [List.length_cons, List.length_nil] at this
    unfold gaussPoly
    linarith

def areaDen (D : ℕ) : ℕ := D.factorial * 2^(D+1) * (3*D+4).factorial

theorem areaPoly_grid (D : ℕ) :
    Grid (areaDen D) ((5/2)^(D+1)) (areaPoly D) ∧ (areaPoly D).length ≤ 3*D+5 := by
  obtain ⟨g, l⟩ := gaussPoly_grid D
  have a := grid_anti (by positivity) g
  refine ⟨a.mono (Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial l)) le_rfl, ?_⟩
  rw [areaPoly, length_anti]
  omega

theorem areaPoly_value (D : ℕ) {x : ℤ} {X : ℚ} (hX : 1 ≤ X) (hx : |(x:ℚ)| ≤ X) :
    Fine (areaDen D) ((3*D+5) * (5/2)^(D+1) * X^(3*D+5)) (evQ (areaPoly D) x) := by
  obtain ⟨g, l⟩ := areaPoly_grid D
  have h := fine_evQ (by positivity) hX hx g
  refine h.mono dvd_rfl ?_
  have l' : ((areaPoly D).length : ℚ) ≤ 3*D+5 := by exact_mod_cast l
  have p1 : X^(areaPoly D).length ≤ X^(3*D+5) := pow_le_pow_right₀ hX l
  have p0 : (0:ℚ) ≤ (5/2)^(D+1) := by positivity
  calc ((areaPoly D).length : ℚ) * (5/2)^(D+1) * X^(areaPoly D).length
      ≤ (3*D+5) * (5/2)^(D+1) * X^(3*D+5) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right l' p0) p1 (by positivity) (by positivity)

end MostLikelyDelaunay.HullTargetsGrid
