-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LineSorting
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Theta

namespace MostLikelyDelaunay.SortingLower

inductive CompTree (n : ℕ) (β : Type) where
  | leaf : β → CompTree n β
  | query : Fin n → Fin n → CompTree n β → CompTree n β → CompTree n β

namespace CompTree

variable {n : ℕ} {β γ : Type} {α : Type*} [LinearOrder α]

def output : CompTree n β → (Fin n → α) → β
  | leaf b, _ => b
  | query i j l r, x => if x i ≤ x j then output l x else output r x

def comparisons : CompTree n β → (Fin n → α) → ℕ
  | leaf _, _ => 0
  | query i j l r, x => (if x i ≤ x j then comparisons l x else comparisons r x)+1

def map (f : β → γ) : CompTree n β → CompTree n γ
  | leaf b => leaf (f b)
  | query i j l r => query i j (map f l) (map f r)

def bind : CompTree n β → (β → CompTree n γ) → CompTree n γ
  | leaf b, f => f b
  | query i j l r, f => query i j (bind l f) (bind r f)

theorem output_map (f : β → γ) (t : CompTree n β) (x : Fin n → α) :
    output (map f t) x = f (output t x) := by
  induction t with
  | leaf b => rfl
  | query i j l r hl hr => simp only [map, output]; split <;> assumption

theorem comparisons_map (f : β → γ) (t : CompTree n β) (x : Fin n → α) :
    comparisons (map f t) x = comparisons t x := by
  induction t with
  | leaf b => rfl
  | query i j l r hl hr => simp only [map, comparisons]; split <;> simp [*]

theorem output_bind (t : CompTree n β) (f : β → CompTree n γ) (x : Fin n → α) :
    output (bind t f) x = output (f (output t x)) x := by
  induction t with
  | leaf b => rfl
  | query i j l r hl hr => simp only [bind, output]; split <;> assumption

theorem comparisons_bind (t : CompTree n β) (f : β → CompTree n γ) (x : Fin n → α) :
    comparisons (bind t f) x = comparisons t x+comparisons (f (output t x)) x := by
  induction t with
  | leaf b => simp [bind, comparisons, output]
  | query i j l r hl hr => simp only [bind, comparisons, output]; split <;> simp [*] <;> omega

theorem card_le (t : CompTree n β) (S : Finset (Fin n → α)) (k : ℕ)
    (depth : ∀ x ∈ S, comparisons t x ≤ k) (inj : Set.InjOn (output t) (S : Set (Fin n → α))) : S.card ≤ 2^k := by
  classical
  induction t generalizing S k with
  | leaf b =>
    have : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => inj hx hy rfl
    exact this.trans (Nat.one_le_two_pow)
  | query i j l r hl hr =>
    rcases S.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · simp [h]
    obtain ⟨k, rfl⟩ : ∃ m, k = m+1 :=
      ⟨k-1, by have := depth y hy; simp only [comparisons] at this; omega⟩
    rw [← Finset.card_filter_add_card_filter_not (fun x : Fin n → α => x i ≤ x j), pow_succ]
    have a := hl (S.filter fun x => x i ≤ x j) k
      (fun x hx => by
        rw [Finset.mem_filter] at hx
        have := depth x hx.1; simp only [comparisons, hx.2, ↓reduceIte] at this; omega)
      (fun x hx y hy e => by
        rw [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        exact inj hx.1 hy.1 (by simp only [output, hx.2, hy.2, ↓reduceIte]; exact e))
    have b := hr (S.filter fun x => ¬ x i ≤ x j) k
      (fun x hx => by
        rw [Finset.mem_filter] at hx
        have := depth x hx.1; simp only [comparisons, hx.2, ↓reduceIte] at this; omega)
      (fun x hx y hy e => by
        rw [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        exact inj hx.1 hy.1 (by simp only [output, hx.2, hy.2, ↓reduceIte]; exact e))
    omega

end CompTree

open CompTree

variable {n : ℕ} {α : Type*} [LinearOrder α]

noncomputable def lg (x : ℝ) : ℝ := Real.log x / Real.log 2

def Sorts (α : Type*) [LinearOrder α] (t : CompTree n (Equiv.Perm (Fin n))) : Prop :=
  ∀ x : Fin n → α, Function.Injective x → StrictMono (x ∘ ⇑(output t x))

theorem output_eq_sort {t : CompTree n (Equiv.Perm (Fin n))} (ht : Sorts α t) {x : Fin n → α}
    (hx : Function.Injective x) : output t x = Tuple.sort x := by
  unfold Sorts at ht
  rw [Tuple.eq_sort_iff]
  exact ⟨(ht x hx).monotone, fun i j hij e => absurd ((output t x).injective (hx e)) hij.ne⟩

theorem lower_bound {t : CompTree n (Equiv.Perm (Fin n))} (ht : Sorts α t) {e : Fin n → α}
    (he : StrictMono e) :
    ∃ x : Fin n → α, Function.Injective x ∧ n.factorial ≤ 2^comparisons t x := by
  classical
  let S := Finset.univ.image fun π : Equiv.Perm (Fin n) => e ∘ ⇑π.symm
  have inj : ∀ π : Equiv.Perm (Fin n), Function.Injective (e ∘ ⇑π.symm) :=
    fun π => he.injective.comp π.symm.injective
  have out : ∀ π : Equiv.Perm (Fin n), output t (e ∘ ⇑π.symm) = π := by
    intro π
    rw [output_eq_sort ht (inj π), eq_comm, Tuple.eq_sort_iff]
    refine ⟨?_, fun i j hij h => absurd (he.injective (by simpa using h)) hij.ne⟩
    intro a b hab; simpa using he.monotone hab
  have card : S.card = n.factorial := by
    rw [Finset.card_image_of_injective _ fun π τ h => by
      have := congrArg (output t) h; rwa [out, out] at this]
    simp [Fintype.card_perm]
  have ne : S.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  obtain ⟨x, hx, hmax⟩ := S.exists_mem_eq_sup ne (comparisons t)
  refine ⟨x, ?_, ?_⟩
  · obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hx; exact inj π
  · rw [← card, ← hmax]
    apply card_le t S _ (fun y hy => Finset.le_sup hy)
    intro y hy z hz h
    obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hz
    rw [out, out] at h; rw [h]

theorem lg_le_of_le {m c : ℕ} (hm : 0 < m) (h : m ≤ 2^c) : lg m ≤ c := by
  have h' : (m : ℝ) ≤ 2^c := by exact_mod_cast h
  have l := Real.log_le_log (by exact_mod_cast hm) h'
  rw [Real.log_pow] at l
  unfold lg
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  exact l

theorem lower_bound_lg {t : CompTree n (Equiv.Perm (Fin n))} (ht : Sorts α t) {e : Fin n → α}
    (he : StrictMono e) :
    ∃ x : Fin n → α, Function.Injective x ∧ lg n.factorial ≤ comparisons t x := by
  obtain ⟨x, hx, h⟩ := lower_bound ht he
  exact ⟨x, hx, lg_le_of_le n.factorial_pos h⟩

theorem prod_succ_eq_factorial (n : ℕ) : ∏ k ∈ Finset.range n, (k+1) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

theorem pow_le_factorial_sq (n : ℕ) : n^n ≤ n.factorial^2 := by
  have rev : ∏ k ∈ Finset.range n, (n-k) = n.factorial := by
    rw [← prod_succ_eq_factorial, ← Finset.prod_range_reflect]
    apply Finset.prod_congr rfl; intro k hk; rw [Finset.mem_range] at hk; omega
  rw [sq]
  nth_rw 1 [← prod_succ_eq_factorial]
  rw [← rev, ← Finset.prod_mul_distrib]
  have := Finset.pow_card_le_prod (Finset.range n) (fun k => (k+1)*(n-k)) n (by
    intro k hk; rw [Finset.mem_range] at hk
    obtain ⟨m, rfl⟩ : ∃ m, n = k+1+m := ⟨n-k-1, by omega⟩
    simp only [show k+1+m-k = m+1 by omega]; nlinarith)
  simpa using this

theorem lg_factorial (n : ℕ) : (n/2 : ℝ) * lg n ≤ lg n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lg]
  have h : ((n : ℝ))^n ≤ (n.factorial : ℝ)^2 := by exact_mod_cast pow_le_factorial_sq n
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at l
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold lg
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right l2]
  push_cast at l; linarith

theorem lg_factorial_half (n : ℕ) : (n/2 : ℝ) * lg (n/2) ≤ lg n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lg]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (lg_factorial n)
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  unfold lg
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith))
    (Real.log_pos (by norm_num)).le

def cmp (x : Fin n → α) (i j : Fin n) : Bool := decide (x i ≤ x j)

def mergeTree : List (Fin n) → List (Fin n) → CompTree n (List (Fin n))
  | [], ys => .leaf ys
  | xs, [] => .leaf xs
  | a::xs, b::ys =>
      .query a b ((mergeTree xs (b::ys)).map (a :: ·)) ((mergeTree (a::xs) ys).map (b :: ·))

theorem merge_run (x : Fin n → α) (xs ys : List (Fin n)) :
    (output (mergeTree xs ys) x, comparisons (mergeTree xs ys) x) =
      LineSorting.merge (cmp x) xs ys := by
  induction xs generalizing ys with
  | nil => simp [mergeTree, LineSorting.merge, output, CompTree.comparisons]
  | cons a xs ih =>
    induction ys with
    | nil => simp [mergeTree, LineSorting.merge, output, CompTree.comparisons]
    | cons b ys jh =>
      by_cases h : x a ≤ x b
      · have c : cmp x a b = true := by simp [cmp, h]
        simp only [mergeTree, output, CompTree.comparisons, h, output_map, comparisons_map,
          LineSorting.merge, c, ↓reduceIte, ← ih (b::ys)]
        exact Prod.ext rfl (Nat.add_comm _ _)
      · have c : cmp x a b = false := by simp [cmp, h]
        simp only [mergeTree, output, CompTree.comparisons, h, output_map, comparisons_map,
          LineSorting.merge, c, Bool.false_eq_true, ↓reduceIte, ← jh]
        exact Prod.ext rfl (Nat.add_comm _ _)

def sortTree : ℕ → List (Fin n) → CompTree n (List (Fin n))
  | 0, xs => .leaf xs
  | k+1, xs =>
      (sortTree k (xs.take (2^k))).bind fun a => (sortTree k (xs.drop (2^k))).bind fun b =>
        mergeTree a b

theorem sort_run (x : Fin n → α) (k : ℕ) (xs : List (Fin n)) :
    (output (sortTree k xs) x, comparisons (sortTree k xs) x) = LineSorting.sort (cmp x) k xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    have a := ih (xs.take (2^k))
    have b := ih (xs.drop (2^k))
    have a1 := congrArg Prod.fst a
    have a2 := congrArg Prod.snd a
    have b1 := congrArg Prod.fst b
    have b2 := congrArg Prod.snd b
    simp only at a1 a2 b1 b2
    simp only [sortTree, LineSorting.sort, output_bind, comparisons_bind, a1, b1]
    rw [← merge_run, ← a2, ← b2]
    exact Prod.ext rfl (Nat.add_assoc _ _ _).symm

def toPerm (l : List (Fin n)) : Equiv.Perm (Fin n) :=
  if h : l.Nodup ∧ (∀ a, a ∈ l) ∧ l.length = n then
    (finCongr h.2.2.symm).trans (List.Nodup.getEquivOfForallMemList l h.1 h.2.1)
  else Equiv.refl _

def mergeSortTree (n : ℕ) : CompTree n (Equiv.Perm (Fin n)) :=
  (sortTree (n.log2+1) (List.finRange n)).map toPerm

theorem merge_sort_spec (x : Fin n → α) :
    (output (sortTree (n.log2+1) (List.finRange n)) x).Perm (List.finRange n) ∧
    (output (sortTree (n.log2+1) (List.finRange n)) x).Pairwise (fun a b => cmp x a b) ∧
    comparisons (sortTree (n.log2+1) (List.finRange n)) x ≤ n*(n.log2+1) := by
  have r := LineSorting.run_spec (cmp x) (fun a b c h1 h2 => by
      simp only [cmp, decide_eq_true_eq] at *; exact le_trans h1 h2)
    (fun a b => by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    (List.finRange n)
  have s := sort_run x (n.log2+1) (List.finRange n)
  have s1 := congrArg Prod.fst s
  have s2 := congrArg Prod.snd s
  simp only at s1 s2
  simp only [LineSorting.run, List.length_finRange] at r
  rw [s1, s2]; exact r

theorem merge_sort_comparisons (x : Fin n → α) :
    comparisons (mergeSortTree n) x ≤ n*(n.log2+1) := by
  rw [mergeSortTree, comparisons_map]; exact (merge_sort_spec x).2.2

theorem merge_sort_sorts : Sorts α (mergeSortTree n) := by
  unfold Sorts
  intro x hx
  obtain ⟨hp, hs, -⟩ := merge_sort_spec x
  rw [mergeSortTree, output_map]
  set l := output (sortTree (n.log2+1) (List.finRange n)) x
  have h : l.Nodup ∧ (∀ a, a ∈ l) ∧ l.length = n :=
    ⟨hp.nodup_iff.mpr (List.nodup_finRange n), fun a => hp.mem_iff.mpr (List.mem_finRange a),
      by rw [hp.length_eq, List.length_finRange]⟩
  have val : ∀ k, toPerm l k = l.get (Fin.cast h.2.2.symm k) := by
    intro k; rw [toPerm, dite_eq_left_of_eq_true (eq_true h)]; rfl
  intro a b hab
  simp only [Function.comp_apply, val]
  have le := List.pairwise_iff_get.mp hs (Fin.cast h.2.2.symm a) (Fin.cast h.2.2.symm b)
    (by simpa using hab)
  simp only [cmp, decide_eq_true_eq] at le
  refine lt_of_le_of_ne le fun e => hab.ne ?_
  have := h.1.get_inj_iff.mp (hx e)
  simpa using this

noncomputable def worst (α : Type*) [LinearOrder α] (n : ℕ) : ℕ :=
  sInf {k | ∃ t : CompTree n (Equiv.Perm (Fin n)), Sorts α t ∧
    ∀ x : Fin n → α, Function.Injective x → comparisons t x ≤ k}

theorem worst_le (α : Type*) [LinearOrder α] (n : ℕ) : worst α n ≤ n*(n.log2+1) :=
  Nat.sInf_le ⟨mergeSortTree n, merge_sort_sorts, fun x _ => merge_sort_comparisons x⟩

theorem factorial_le_worst {e : Fin n → α} (he : StrictMono e) : n.factorial ≤ 2^worst α n := by
  obtain ⟨t, ht, hk⟩ := Nat.sInf_mem (s := {k | ∃ t : CompTree n (Equiv.Perm (Fin n)), Sorts α t ∧
    ∀ x : Fin n → α, Function.Injective x → comparisons t x ≤ k})
    ⟨_, mergeSortTree n, merge_sort_sorts, fun x _ => merge_sort_comparisons x⟩
  obtain ⟨x, hx, h⟩ := lower_bound ht he
  exact h.trans (Nat.pow_le_pow_right (by norm_num) (hk x hx))

theorem worst_bounds {e : Fin n → α} (he : StrictMono e) :
    lg n.factorial ≤ worst α n ∧ worst α n ≤ n*(n.log2+1) :=
  ⟨lg_le_of_le n.factorial_pos (factorial_le_worst he), worst_le α n⟩

theorem rational_keys (n : ℕ) : StrictMono fun i : Fin n => ((i : ℕ) : ℚ) :=
  fun a b h => by simpa using h

theorem log2_le_lg (n : ℕ) : (n.log2 : ℝ) ≤ lg n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lg, Nat.log2]
  have h : ((2:ℝ))^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le hn.ne'
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at l
  unfold lg
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  exact l

theorem worst_theta (α : Type*) [LinearOrder α] (keys : ∀ n, ∃ e : Fin n → α, StrictMono e) :
    (fun n : ℕ => (worst α n : ℝ)) =Θ[Filter.atTop] fun n : ℕ => (n : ℝ) * Real.log n := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · refine Asymptotics.IsBigO.of_bound (2/Real.log 2) (Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
    have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have logn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) n2
    have up : (worst α n : ℝ) ≤ n*(n.log2+1) := by exact_mod_cast worst_le α n
    have lgn := log2_le_lg n
    unfold lg at lgn
    have one : (1:ℝ) ≤ Real.log n / Real.log 2 := by rw [le_div_iff₀ l2]; linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (worst α n : ℝ) ≤ n*(n.log2+1) := up
      _ ≤ n*(2*(Real.log n / Real.log 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = 2/Real.log 2*(n*Real.log n) := by ring
  · refine Asymptotics.IsBigO.of_bound (2*Real.log 2) (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨e, he⟩ := keys n
    have lo := (lg_factorial n).trans (worst_bounds he).1
    unfold lg at lo
    rw [Real.norm_of_nonneg (by have := Real.log_nonneg n1; positivity),
      Real.norm_of_nonneg (by positivity)]
    rw [← mul_div_assoc, div_le_iff₀ l2] at lo
    nlinarith

theorem real_keys (n : ℕ) : StrictMono fun i : Fin n => ((i : ℕ) : ℝ) :=
  fun a b h => by simpa using h

theorem worst_theta_rat :
    (fun n : ℕ => (worst ℚ n : ℝ)) =Θ[Filter.atTop] fun n : ℕ => (n : ℝ) * Real.log n :=
  worst_theta ℚ fun n => ⟨_, rational_keys n⟩

theorem worst_theta_real :
    (fun n : ℕ => (worst ℝ n : ℝ)) =Θ[Filter.atTop] fun n : ℕ => (n : ℝ) * Real.log n :=
  worst_theta ℝ fun n => ⟨_, real_keys n⟩

end MostLikelyDelaunay.SortingLower
