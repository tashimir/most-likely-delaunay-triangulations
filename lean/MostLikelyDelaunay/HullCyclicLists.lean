-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullCyclic
import MostLikelyDelaunay.HullJitterCoupling

namespace MostLikelyDelaunay.HullCyclicLists

open Set IncirclePolynomial HullLabelDecoder HullCyclic HullJitterCoupling

variable {L : Type*}

theorem orient_swap (a b c : Point) : orient b a c = -orient a b c := by unfold orient; ring

theorem orient_swap_right (a b c : Point) : orient a c b = -orient a b c := by unfold orient; ring

theorem orient_left (a c : Point) : orient a c a = 0 := by unfold orient; ring

theorem orient_right (a c : Point) : orient a c c = 0 := by unfold orient; ring

theorem orient_combo (a b x y : Point) {t u : ℝ} (h : t + u = 1) :
    orient a b (t • x + u • y) = t * orient a b x + u * orient a b y := by
  simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination ((b.1-a.1)*a.2 - (b.2-a.2)*a.1) * h

theorem convex_left (a b : Point) : Convex ℝ {z : Point | 0 ≤ orient a b z} := by
  intro x hx y hy t u ht hu h
  change 0 ≤ orient a b (t • x + u • y)
  rw [orient_combo a b x y h]
  exact add_nonneg (mul_nonneg ht hx) (mul_nonneg hu hy)

private theorem convex_wedge (a b c : Point) :
    Convex ℝ {z : Point | 0 < orient a b z + orient c a z} := by
  intro x hx y hy t u ht hu h
  change 0 < orient a b x + orient c a x at hx
  change 0 < orient a b y + orient c a y at hy
  change 0 < orient a b (t • x + u • y) + orient c a (t • x + u • y)
  rw [orient_combo a b x y h, orient_combo c a x y h]
  rcases ht.eq_or_lt with rfl | tp
  · have u1 : u = 1 := by linarith
    subst u1
    linarith
  · nlinarith [mul_pos tp hx, mul_nonneg hu hy.le]

theorem mem_hull_of_orient {s : Set Point} {a b c v : Point} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hα : 0 < orient b c v) (hβ : 0 ≤ orient c a v) (hγ : 0 ≤ orient a b v) :
    v ∈ convexHull ℝ s := by
  have total : orient b c v + orient c a v + orient a b v = orient a b c := by
    unfold orient; ring
  have D : 0 < orient a b c := by linarith
  obtain ⟨α, β, γ, α0, β0, γ0, tot, px, py⟩ : ∃ α β γ : ℝ, 0 < α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
      α + β + γ = 1 ∧ α*a.1 + β*b.1 + γ*c.1 = v.1 ∧ α*a.2 + β*b.2 + γ*c.2 = v.2 := by
    refine ⟨orient b c v / orient a b c, orient c a v / orient a b c, orient a b v / orient a b c,
      div_pos hα D, div_nonneg hβ D.le, div_nonneg hγ D.le, ?_, ?_, ?_⟩
    · rw [← add_div, ← add_div, total, div_self D.ne']
    · field_simp [D.ne']
      unfold orient
      ring
    · field_simp [D.ne']
      unfold orient
      ring
  have conv : Convex ℝ (convexHull ℝ s) := convex_convexHull ℝ _
  have d0 : 0 < α + β := by linarith
  have unit : α/(α+β) + β/(α+β) = 1 := by rw [← add_div, div_self d0.ne']
  have edge := conv (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
    (div_pos α0 d0).le (div_nonneg β0 d0.le) unit
  have inside := conv edge (subset_convexHull ℝ _ hc) d0.le γ0 (by linarith only [tot])
  have mix (x y : ℝ) : (α+β)*(α/(α+β)*x+β/(α+β)*y) = α*x+β*y := by
    field_simp [d0.ne']
  convert inside using 2
  apply Prod.ext
  · change v.1 = (α+β)*(α/(α+β)*a.1+β/(α+β)*b.1) + γ*c.1
    rw [mix]; linarith only [px]
  · change v.2 = (α+β)*(α/(α+β)*a.2+β/(α+β)*b.2) + γ*c.2
    rw [mix]; linarith only [py]

theorem edges_eq (xs : List L) : edges xs = xs.zip (xs.rotate 1) := by
  cases xs with
  | nil => rfl
  | cons x t => rw [List.rotate_eq_drop_append_take (by simp)]; rfl

theorem edge_of {xs : List L} {i k : ℕ} (hi : i < xs.length) (hk : k < xs.length)
    (e : (i + 1) % xs.length = k) : (xs[i], xs[k]) ∈ edges xs := by
  subst e
  rw [edges_eq, List.mem_iff_getElem]
  refine ⟨i, by simpa using hi, ?_⟩
  simp [List.getElem_rotate]

theorem mem_edges {xs : List L} {a b : L} (h : (a, b) ∈ edges xs) :
    ∃ i k, ∃ hi : i < xs.length, ∃ hk : k < xs.length,
      (i + 1) % xs.length = k ∧ xs[i] = a ∧ xs[k] = b := by
  rw [edges_eq, List.mem_iff_getElem] at h
  obtain ⟨i, hi, e⟩ := h
  have hi' : i < xs.length := by simpa using hi
  refine ⟨i, (i + 1) % xs.length, hi', Nat.mod_lt _ (by omega), rfl, ?_⟩
  simp only [List.getElem_zip, List.getElem_rotate, Prod.mk.injEq] at e
  exact e

theorem left_mem {xs : List L} {a b : L} (h : (a, b) ∈ edges xs) : a ∈ xs := by
  rw [edges_eq] at h
  exact (List.of_mem_zip h).1

theorem exists_succ {xs : List L} {a : L} (ha : a ∈ xs) : ∃ b, (a, b) ∈ edges xs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  exact ⟨_, edge_of hi (Nat.mod_lt _ (by omega)) rfl⟩

private theorem next_mod {i n : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i + 1 = n by omega, Nat.mod_self]

theorem around {xs : List L} (len : 3 ≤ xs.length) (nd : xs.Nodup) {a : L} (ha : a ∈ xs) :
    ∃ b c, (a, b) ∈ edges xs ∧ (c, a) ∈ edges xs ∧ b ≠ c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, back, ne⟩ : ∃ j, j < xs.length ∧ (j + 1) % xs.length = i ∧
      (i + 1) % xs.length ≠ j := by
    rw [next_mod hi]
    by_cases h0 : i = 0
    · refine ⟨xs.length - 1, by omega, ?_, ?_⟩
      · rw [next_mod (show xs.length - 1 < xs.length by omega)]
        split_ifs <;> omega
      · split_ifs <;> omega
    · refine ⟨i - 1, by omega, ?_, ?_⟩
      · rw [next_mod (show i - 1 < xs.length by omega)]
        split_ifs <;> omega
      · split_ifs <;> omega
  refine ⟨xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega)), xs[j],
    edge_of hi _ rfl, edge_of hj hi back, ?_⟩
  intro e
  exact ne ((nd.getElem_inj_iff).mp e)

theorem chain_pairs {R : L → L → Prop} (b : L) : ∀ (l : List L), List.IsChain R (l ++ [b]) →
    ∀ e ∈ l.zip (l.tail ++ [b]), R e.1 e.2
  | [], _, e, he => by simp at he
  | [x], h, e, he => by
    simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
      List.mem_singleton] at he
    subst he
    simpa [List.isChain_cons_cons] using h
  | x :: y :: t, h, e, he => by
    simp only [List.cons_append, List.isChain_cons_cons] at h
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1
    · exact chain_pairs b (y :: t) (by simpa using h.2) e (by simpa using he)

theorem forall_edges {R : L → L → Prop} {xs : List L} {a : L} (ha : xs.head? = some a)
    (h : List.IsChain R (xs ++ [a])) {b c : L} (he : (b, c) ∈ edges xs) : R b c := by
  cases xs with
  | nil => simp [edges] at he
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    exact chain_pairs x (x :: t) h (b, c) he

theorem vertex_of_mem {p : L → Point} {xs : List L} (hs : supported p xs) {a : L}
    (ha : a ∈ xs) : vertex p a := by
  obtain ⟨len, nd, E⟩ := hs
  obtain ⟨b, c, hb, hc, bc⟩ := around len nd ha
  obtain ⟨ab, Eb⟩ := E a b hb
  obtain ⟨ca, Ec⟩ := E c a hc
  intro inside
  have sub : range (fun j : {j // j ≠ a} => p j) ⊆
      {z | 0 < orient (p a) (p b) z + orient (p c) (p a) z} := by
    rintro _ ⟨⟨d, da⟩, rfl⟩
    change 0 < orient (p a) (p b) (p d) + orient (p c) (p a) (p d)
    by_cases db : d = b
    · rw [db, orient_right]
      linarith [Ec b bc ab.symm]
    · by_cases dc : d = c
      · rw [dc, orient_left]
        linarith [Eb c ca bc.symm]
      · linarith [Eb d da db, Ec d dc da]
  have h := convexHull_min sub (convex_wedge _ _ _) inside
  change 0 < orient (p a) (p b) (p a) + orient (p c) (p a) (p a) at h
  rw [orient_left, orient_right] at h
  linarith

private theorem crossing (g : ℕ → ℝ) (h1 : 0 < g 1) : ∀ n, 1 ≤ n → g n < 0 →
    ∃ j, 1 ≤ j ∧ j < n ∧ 0 ≤ g j ∧ g (j + 1) ≤ 0
  | 0, h, _ => absurd h (by norm_num)
  | n + 1, _, hn => by
    rcases Nat.eq_zero_or_pos n with rfl | np
    · exact absurd h1 (not_lt.mpr hn.le)
    by_cases gk : 0 ≤ g n
    · exact ⟨n, np, by omega, gk, hn.le⟩
    · obtain ⟨j, a, b, c, d⟩ := crossing g h1 n np (lt_of_not_ge gk)
      exact ⟨j, a, by omega, c, d⟩

theorem inside {p : L → Point} {xs : List L} (hs : supported p xs) {v : L} (hv : v ∉ xs) :
    p v ∈ convexHull ℝ (p '' {x | x ∈ xs}) := by
  obtain ⟨len, nd, E⟩ := hs
  have mem (i : ℕ) (hi : i < xs.length) : p xs[i] ∈ p '' {x | x ∈ xs} :=
    ⟨xs[i], List.getElem_mem hi, rfl⟩
  have away (i : ℕ) (hi : i < xs.length) : v ≠ xs[i] := fun e => hv (e ▸ List.getElem_mem hi)
  have edge (j : ℕ) (hj : j + 1 < xs.length) : 0 < orient (p xs[j]) (p xs[j+1]) (p v) :=
    (E _ _ (edge_of (by omega) hj (Nat.mod_eq_of_lt hj))).2 v (away j (by omega)) (away (j+1) hj)
  have hn1 : xs.length - 1 < xs.length := by omega
  have h0 : 0 < xs.length := by omega
  have close : (0:ℝ) < orient (p xs[xs.length - 1]) (p xs[0]) (p v) := by
    have e := edge_of (xs := xs) (i := xs.length - 1) (k := 0) hn1 h0
      (by rw [Nat.sub_add_cancel (show 1 ≤ xs.length by omega), Nat.mod_self])
    exact (E _ _ e).2 v (away _ hn1) (away 0 h0)
  let g : ℕ → ℝ := fun k => if h : k < xs.length then orient (p xs[0]) (p xs[k]) (p v) else 0
  have gval (k : ℕ) (hk : k < xs.length) : g k = orient (p xs[0]) (p xs[k]) (p v) := by
    simp [g, hk]
  have g1 : 0 < g 1 := by
    rw [gval 1 (by omega)]
    exact edge 0 (by omega)
  have gn : g (xs.length - 1) < 0 := by
    rw [gval (xs.length - 1) hn1, orient_swap]
    linarith
  obtain ⟨j, j1, jn, gj, gj1⟩ := crossing g g1 (xs.length - 1) (by omega) gn
  have hj : j + 1 < xs.length := by omega
  rw [gval j (by omega)] at gj
  rw [gval (j + 1) hj] at gj1
  refine mem_hull_of_orient (mem 0 h0) (mem j (by omega)) (mem (j+1) hj) (edge j hj) ?_ gj
  rw [orient_swap]
  linarith

theorem not_vertex {p : L → Point} {xs : List L} (hs : supported p xs) {v : L} (hv : v ∉ xs) :
    ¬ vertex p v := by
  intro h
  apply h
  refine convexHull_mono ?_ (inside hs hv)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, fun e => hv (e ▸ hx)⟩, rfl⟩

theorem mem_iff_vertex {p : L → Point} {xs : List L} (hs : supported p xs) (a : L) :
    a ∈ xs ↔ vertex p a :=
  ⟨vertex_of_mem hs, fun h => by_contra fun ha => not_vertex hs ha h⟩

theorem weak_of_edge {p : L → Point} {xs : List L} (hs : supported p xs) {a b : L}
    (h : (a, b) ∈ edges xs) (d : L) : 0 ≤ orient (p a) (p b) (p d) := by
  obtain ⟨_, E⟩ := hs.2.2 a b h
  by_cases da : d = a
  · rw [da, orient_left]
  by_cases db : d = b
  · rw [db, orient_right]
  exact (E d da db).le

theorem succ_unique {p : L → Point} {xs : List L} (hs : supported p xs) {a b c : L}
    (hb : (a, b) ∈ edges xs) (weak : ∀ d, 0 ≤ orient (p a) (p c) (p d)) (ca : c ≠ a) :
    c = b := by
  by_contra cb
  have pos := (hs.2.2 a b hb).2 c ca cb
  have neg := weak b
  rw [orient_swap_right] at neg
  linarith

private theorem get_idx {xs : List L} {i j : ℕ} {hi : i < xs.length} {hj : j < xs.length}
    (e : i = j) : xs[i] = xs[j] := by
  subst e; rfl

theorem rotation_of_edges {xs ys : List L} (nx : xs.Nodup) (ny : ys.Nodup)
    (mem : ∀ a, a ∈ xs ↔ a ∈ ys) (step : ∀ a b, (a, b) ∈ edges ys → (a, b) ∈ edges xs) :
    ∃ k, ys = xs.rotate k := by
  have len : xs.length = ys.length :=
    ((List.perm_ext_iff_of_nodup nx ny).mpr mem).length_eq
  rcases Nat.eq_zero_or_pos ys.length with h0 | pos
  · refine ⟨0, ?_⟩
    rw [List.rotate_zero, List.eq_nil_of_length_eq_zero h0,
      List.eq_nil_of_length_eq_zero (len.trans h0)]
  obtain ⟨k, hk, hk0⟩ := List.mem_iff_getElem.mp ((mem _).mpr (List.getElem_mem pos))
  have claim : ∀ j (hj : j < ys.length),
      ys[j] = xs[(j + k) % xs.length]'(Nat.mod_lt _ (by omega)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [← hk0]
      exact get_idx (by rw [Nat.zero_add, Nat.mod_eq_of_lt hk])
    | succ j ih =>
      intro hj
      have e := step _ _ (edge_of (xs := ys) (i := j) (k := j + 1) (by omega) hj
        (Nat.mod_eq_of_lt hj))
      obtain ⟨i, i', hi, hi', next, ei, ei'⟩ := mem_edges e
      have ii : i = (j + k) % xs.length := (nx.getElem_inj_iff).mp (ei.trans (ih (by omega)))
      rw [← ei']
      apply get_idx
      rw [← next, ii, Nat.mod_add_mod, show j + k + 1 = j + 1 + k by omega]
  refine ⟨k, List.ext_getElem (by simp [len]) fun j h1 h2 => ?_⟩
  rw [claim j h1, List.getElem_rotate]

theorem supported_rotation {p : L → Point} {xs ys : List L} (hx : supported p xs)
    (hy : supported p ys) : ∃ k, ys = xs.rotate k := by
  refine rotation_of_edges hx.2.1 hy.2.1
    (fun a => (mem_iff_vertex hx a).trans (mem_iff_vertex hy a).symm) ?_
  intro a c hc
  have ha : a ∈ xs := (mem_iff_vertex hx a).mpr ((mem_iff_vertex hy a).mp (left_mem hc))
  obtain ⟨b, hb⟩ := exists_succ ha
  have cb : c = b := succ_unique hx hb (weak_of_edge hy hc) (hy.2.2 a c hc).1.symm
  exact cb ▸ hb

theorem boundary_mem {A I : Type*} {xs ys : List (A ⊕ I)} (h : boundary xs = boundary ys)
    (a : A ⊕ I) : a ∈ xs ↔ a ∈ ys := by
  have g := Quot.eqvGen_exact h
  clear h
  induction g with
  | rel x y r => rcases r with rfl | ⟨k, rfl⟩ <;> simp
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem realizes_unique {A I : Type*} {p : A ⊕ I → Point} {h₁ h₂ : Boundary A I}
    (r₁ : realizes p h₁) (r₂ : realizes p h₂) : h₁ = h₂ := by
  obtain ⟨xs, rfl, hx⟩ := r₁
  obtain ⟨ys, rfl, hy⟩ := r₂
  obtain ⟨k, rfl⟩ := supported_rotation hx hy
  exact Quot.sound (Or.inr ⟨k, rfl⟩)

theorem vertex_mem_of_realizes {A I : Type*} {p : A ⊕ I → Point} {xs : List (A ⊕ I)}
    (hs : supported p xs) {a : A ⊕ I} (ha : vertex p a) : a ∈ xs :=
  (mem_iff_vertex hs a).mpr ha

end MostLikelyDelaunay.HullCyclicLists
