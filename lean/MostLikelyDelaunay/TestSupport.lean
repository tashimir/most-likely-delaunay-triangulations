-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.SiteProjection
import MostLikelyDelaunay.FailureTransfer

namespace MostLikelyDelaunay.TestSupport

open SiteProjection BlockLaw

variable {I E : Type*} [DecidableEq I] [DecidableEq E]

def slots (g : CellTests.LinearCycle I) (h : Bridges I E) :
    I ⊕ E → Finset (Slot I E)
  | .inl i => {.inl (.inl i), .inl (.inl (g.predecessor i)), .inl (.inr i), .inr (.inl i)}
  | .inr e => {.inl (.inr (h.left e)), .inl (.inr (h.right e)),
               .inr (.inr (.inl e)), .inr (.inr (.inr e))}

theorem slots_card (g : CellTests.LinearCycle I) (h : Bridges I E) (q : I ⊕ E) :
    (slots g h q).card ≤ 4 := by
  have bound (a b c d : Slot I E) : ({a,b,c,d} : Finset (Slot I E)).card ≤ 4 := by
    have h₁ := Finset.card_insert_le a ({b,c,d} : Finset (Slot I E))
    have h₂ := Finset.card_insert_le b ({c,d} : Finset (Slot I E))
    have h₃ : ({c,d} : Finset (Slot I E)).card ≤ 2 := Finset.card_le_two
    omega
  cases q <;> apply bound

theorem value_congr (g : CellTests.LinearCycle I) (h : Bridges I E) (q : I ⊕ E)
    {a b : Slot I E → ℝ} (agree : ∀ z ∈ slots g h q, a z = b z) :
    Pattern.value g h (pack a) q = Pattern.value g h (pack b) q := by
  cases q with
  | inl i =>
    change _ * a _ + _ * a _ + _ * a _ + _ - a _ =
      _ * b _ + _ * b _ + _ * b _ + _ - b _
    rw [agree _ (by simp [slots] : Sum.inl (Sum.inl i) ∈ slots g h (Sum.inl i)),
        agree _ (by simp [slots] : Sum.inl (Sum.inl (g.predecessor i)) ∈ slots g h (Sum.inl i)),
        agree _ (by simp [slots] : Sum.inl (Sum.inr i) ∈ slots g h (Sum.inl i)),
        agree _ (by simp [slots] : Sum.inr (Sum.inl i) ∈ slots g h (Sum.inl i))]
  | inr e =>
    change _ * a _ + _ * a _ - _ * a _ - a _ = _ * b _ + _ * b _ - _ * b _ - b _
    rw [agree _ (by simp [slots] : Sum.inr (Sum.inr (Sum.inl e)) ∈ slots g h (Sum.inr e)),
        agree _ (by simp [slots] : Sum.inl (Sum.inr (h.left e)) ∈ slots g h (Sum.inr e)),
        agree _ (by simp [slots] : Sum.inl (Sum.inr (h.right e)) ∈ slots g h (Sum.inr e)),
        agree _ (by simp [slots] : Sum.inr (Sum.inr (Sum.inr e)) ∈ slots g h (Sum.inr e))]

private theorem anchored {C : Type*} [DecidableEq C] (s : Finset C) (a : C)
    (unique : ∀ q ∈ s, q ≠ a → ∀ r ∈ s, r ≠ a → q = r) : s.card ≤ 2 := by
  have h : (s.erase a).card ≤ 1 := Finset.card_le_one.mpr fun q hq r hr =>
    unique q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1 r
      (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1
  by_cases ha : a ∈ s
  · have := Finset.card_erase_add_one ha
    omega
  · rw [Finset.erase_eq_of_notMem ha] at h
    omega

theorem degree (g : CellTests.LinearCycle I) (h : Bridges I E)
    (pred : Function.Injective g.predecessor)
    (one : ∀ i e f, (i = h.left e ∨ i = h.right e) → (i = h.left f ∨ i = h.right f) → e = f)
    (z : Slot I E) (s : Finset (I ⊕ E)) (inside : ∀ q ∈ s, z ∈ slots g h q) :
    s.card ≤ 2 := by
  rcases z with (i|i) | (i|(e|e))
  · apply anchored s (.inl i)
    intro q hq nq r hr nr
    have hq' := inside q hq
    have hr' := inside r hr
    cases q <;> cases r <;> simp_all [slots]
    apply pred
    grind
  · apply anchored s (.inl i)
    intro q hq nq r hr nr
    have hq' := inside q hq
    have hr' := inside r hr
    cases q <;> cases r <;> simp_all [slots]
    apply one i <;> grind
  · apply anchored s (.inl i)
    intro q hq nq
    have hq' := inside q hq
    cases q <;> simp_all [slots]
  · apply anchored s (.inr e)
    intro q hq nq
    have hq' := inside q hq
    cases q <;> simp_all [slots]
  · apply anchored s (.inr e)
    intro q hq nq
    have hq' := inside q hq
    cases q <;> simp_all [slots]

section Read

variable {X J : Type*}

theorem read_congr (g : CellTests.LinearCycle I) (h : Bridges I E)
    (label : Slot I E → J) (proj : Slot I E → X → ℝ) (q : I ⊕ E)
    {x y : J → X} (eqs : ∀ z ∈ slots g h q, x (label z) = y (label z)) :
    Pattern.readout g h (state label proj x) q = Pattern.readout g h (state label proj y) q := by
  unfold Pattern.readout
  rw [show Pattern.value g h (state label proj x) q = Pattern.value g h (state label proj y) q
      from value_congr g h q (fun z hz => congrArg (proj z) (eqs z hz))]

theorem event_local {B : Type*} {I E : B → Type*} [∀ b,DecidableEq (I b)] [∀ b,DecidableEq (E b)]
    (g : ∀ b, CellTests.LinearCycle (I b)) (h : ∀ b, Bridges (I b) (E b))
    (label : ∀ b, Slot (I b) (E b) → J) (proj : ∀ b, Slot (I b) (E b) → X → ℝ)
    (large : Finset J) (holes : ∀ b, Finset (I b ⊕ E b)) (s : ∀ b, I b ⊕ E b → Bool)
    (cover : ∀ b q, q ∉ holes b → ∀ z ∈ slots (g b) (h b) q, label b z ∉ large)
    {x y : J → X} (same : ∀ j, j ∉ large → x j = y j) :
    let f := fun b => Pattern.readout (g b) (h b) ∘ state (label b) (proj b)
    x ∈ FailureTransfer.readEvent f holes s ↔ y ∈ FailureTransfer.readEvent f holes s := by
  intro f
  have eqs b q (hq : q ∉ holes b) : f b x q = f b y q :=
    read_congr _ _ _ _ _ (fun z hz => same _ (cover b q hq z hz))
  exact ⟨fun hx b q hq => (eqs b q hq).symm.trans (hx b q hq),
    fun hy b q hq => (eqs b q hq).trans (hy b q hq)⟩

end Read
section Global

variable {B J : Type*} {I E : B → Type*} [∀ b,DecidableEq (I b)] [∀ b,DecidableEq (E b)]
    [∀ b,Fintype (I b)] [∀ b,Fintype (E b)]

theorem source_bounds (g : ∀ b, CellTests.LinearCycle (I b)) (h : ∀ b, Bridges (I b) (E b))
    (pred : ∀ b, Function.Injective (g b).predecessor)
    (one : ∀ b i e f, (i = (h b).left e ∨ i = (h b).right e) →
      (i = (h b).left f ∨ i = (h b).right f) → e = f)
    (label : ∀ b, Slot (I b) (E b) → J)
    (inj : Function.Injective (fun u : Σ b, Slot (I b) (E b) => label u.1 u.2))
    (j : J) (s : Finset (Σ b, I b ⊕ E b))
    (inc : ∀ c ∈ s, ∃ z ∈ slots (g c.1) (h c.1) c.2, label c.1 z = j) :
    s.card ≤ 2 ∧ ∀ c ∈ s, ∀ d ∈ s, c.1 = d.1 := by
  classical
  by_cases empty : s = ∅
  · simp [empty]
  obtain ⟨⟨b,q⟩,hq⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨z,_,hz⟩ := inc ⟨b,q⟩ hq
  let rows := Finset.univ.filter (fun r => z ∈ slots (g b) (h b) r)
  let insertBlock : (I b ⊕ E b) ↪ (Σ b, I b ⊕ E b) :=
    ⟨fun a => ⟨b,a⟩,fun _ _ eq => Sigma.mk.inj_iff.mp eq |>.2 |> eq_of_heq⟩
  have sub : s ⊆ rows.map insertBlock := by
    rintro ⟨d,r⟩ hr
    obtain ⟨w,hw,hwj⟩ := inc ⟨d,r⟩ hr
    have eq : (⟨d,w⟩ : Σ b, Slot (I b) (E b)) = ⟨b,z⟩ := inj (hwj.trans hz.symm)
    cases eq
    exact Finset.mem_map.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,rfl⟩
  constructor
  · exact (Finset.card_le_card sub).trans ((Finset.card_map _).le.trans (degree (g b) (h b) (pred b)
      (one b) z rows fun _ hr => (Finset.mem_filter.mp hr).2))
  · intro c hc d hd
    obtain ⟨c',_,rfl⟩ := Finset.mem_map.mp (sub hc)
    obtain ⟨d',_,rfl⟩ := Finset.mem_map.mp (sub hd)
    rfl

end Global
end MostLikelyDelaunay.TestSupport
