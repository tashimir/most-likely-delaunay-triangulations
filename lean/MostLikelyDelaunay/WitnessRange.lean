-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.WitnessFaces
import MostLikelyDelaunay.SingleConstruction

namespace MostLikelyDelaunay.WitnessRange
open GridEdgeListProducer GridSparseLabels GridForest PlaneEmbeddingForest PlaneEmbeddingOrient
open PlaneEmbeddingOrder PlaneEmbeddingPorts PlaneEmbeddingHandshake BitGridInputEmbedding
open SingleConstruction

def ndarts (raw : List Arc) : List Arc := raw ++ raw.map Prod.swap

def vals {n : ℕ} (d : Port n) : Arc := (d.1.val, d.2.val)

theorem vals_injective {n : ℕ} : Function.Injective (vals : Port n → Arc) := by
  intro a b h
  simp only [vals, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

def TurnsN (F : ℕ → ℕ → ℕ) (v p a b : ℕ) : Prop :=
  F p v = F v a ∧ F a v = F v b ∧ F b v = F v p

theorem TurnsN.rotate {F : ℕ → ℕ → ℕ} {v p a b : ℕ} (h : TurnsN F v p a b) : TurnsN F v a b p :=
  ⟨h.2.1, h.2.2, h.1⟩

theorem TurnsN.perm {F : ℕ → ℕ → ℕ} {v x y z p l r : ℕ} (h : TurnsN F v x y z)
    (hp : p = x ∨ p = y ∨ p = z) (hl : l = x ∨ l = y ∨ l = z) (hr : r = x ∨ r = y ∨ r = z)
    (pl : p ≠ l) (pr : p ≠ r) (lr : l ≠ r) : TurnsN F v p l r ∨ TurnsN F v p r l := by
  rcases hp with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl pl | exact absurd rfl pr | exact absurd rfl lr
    | exact Or.inl h | exact Or.inr h
    | exact Or.inl h.rotate | exact Or.inr h.rotate
    | exact Or.inl h.rotate.rotate | exact Or.inr h.rotate.rotate

def faceOf (f : ℕ) (hf : 0 < f) (F : ℕ → ℕ → ℕ) {n : ℕ} (d : Port n) : Fin f :=
  ⟨F d.1.val d.2.val % f, Nat.mod_lt _ hf⟩

section
variable {raw : List Arc} {N : ℕ} (hn : names raw = List.range N)
include hn

theorem length_names : (names raw).length = N := by rw [hn, List.length_range]

theorem mem_names {v : ℕ} (h : v < N) : v ∈ names raw := by
  rw [hn]
  exact List.mem_range.mpr h

theorem lt_of_mem {v : ℕ} (h : v ∈ names raw) : v < N := by
  rw [hn] at h
  exact List.mem_range.mp h

theorem decode_eq : decode raw = vals := by
  funext d
  have e (i : Fin (names raw).length) : (names raw).get i = i.val := by
    rw [List.get_eq_getElem, List.getElem_of_eq hn, List.getElem_range]
  simp only [decode, vals, e]

theorem encoded_vals : (encoded raw).map vals = raw := decode_eq hn ▸ restores raw

theorem mem_encoded {d : Port (names raw).length} : d ∈ encoded raw ↔ vals d ∈ raw := by
  constructor
  · intro h
    have m := List.mem_map_of_mem (f := vals) h
    rwa [encoded_vals hn] at m
  · intro h
    have m : vals d ∈ (encoded raw).map vals := by
      rw [encoded_vals hn]
      exact h
    obtain ⟨e, he, eq⟩ := List.mem_map.mp m
    rwa [← vals_injective eq]

theorem darts_vals : (darts (encoded raw)).map vals = ndarts raw := by
  have sw : (vals ∘ Prod.swap : Port (names raw).length → Arc) = Prod.swap ∘ vals := rfl
  simp only [darts, ndarts, List.map_append, List.map_map, sw]
  rw [← List.map_map, encoded_vals hn]

theorem mem_darts {d : Port (names raw).length} : d ∈ darts (encoded raw) ↔ vals d ∈ ndarts raw := by
  rw [← darts_vals hn]
  constructor
  · exact List.mem_map_of_mem
  · intro h
    obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    rwa [← vals_injective eq]

theorem darts_nodup (simple : Simple raw) : (darts (encoded raw)).Nodup := by
  apply List.Nodup.of_map vals
  rw [darts_vals hn]
  exact simple

theorem atVertex_vals (v : Fin (names raw).length) :
    (atVertex (encoded raw) v).map vals = (ndarts raw).filter (fun e => e.1 == v.val) := by
  unfold atVertex
  rw [← darts_vals hn, List.filter_map]
  congr 1
  apply List.filter_congr
  intro d _
  change (d.1 == v) = (d.1.val == v.val)
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact Fin.val_inj.symm

theorem cubic_of_degree (degree : Degree raw) (simple : Simple raw) :
    (∀ v, (atVertex (encoded raw) v).length = 3) ∧ (darts (encoded raw)).Nodup := by
  refine ⟨fun v => ?_, darts_nodup hn simple⟩
  rw [← List.length_map (f := vals), atVertex_vals hn]
  exact degree v.val (mem_names hn (v.isLt.trans_eq (length_names hn)))

theorem key_eq (h0 : 0 < N) (parent : ∀ v, 0 < v → v < N → ∃ w < v, (w, v) ∈ ndarts raw)
    (u v : Fin (names raw).length) : key (encoded raw) u = key (encoded raw) v := by
  have hl := length_names hn
  have z : 0 < (names raw).length := hl ▸ h0
  have reach (a : Fin (names raw).length) : Reach (encoded raw) a ⟨0, z⟩ := by
    obtain ⟨a, ha⟩ := a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      rcases Nat.eq_zero_or_pos a with rfl | pos
      · exact .refl _
      · obtain ⟨w, hw, hd⟩ := parent a pos (ha.trans_eq hl)
        have hwN : w < (names raw).length := hw.trans ha
        have step : Reach (encoded raw) ⟨a, ha⟩ ⟨w, hwN⟩ := by
          rcases List.mem_append.mp hd with h | h
          · exact .symm _ _ (.rel _ _ ((mem_encoded hn).mpr h))
          · obtain ⟨e, he, eq⟩ := List.mem_map.mp h
            have back : ((a, w) : Arc) ∈ raw := by
              have ee : e = (a, w) := by simpa using congrArg Prod.swap eq
              rw [← ee]
              exact he
            exact .rel _ _ ((mem_encoded hn).mpr back)
        exact .trans _ _ _ step (ih w hw hwN)
  exact ((correct (encoded raw)).2.2 u v).mpr (.trans _ _ _ (reach u) (.symm _ _ (reach v)))

theorem localVertices_card (h0 : 0 < N)
    (parent : ∀ v, 0 < v → v < N → ∃ w < v, (w, v) ∈ ndarts raw) (v : Fin (names raw).length) :
    (localVertices (encoded raw) v).card = N := by
  have all : localVertices (encoded raw) v = Finset.univ := by
    ext u
    simp only [localVertices, Finset.mem_filter, Finset.mem_univ, true_and,
      key_eq hn h0 parent u v]
  rw [all, Finset.card_univ, Fintype.card_fin, length_names hn]

theorem localEdges_length (h0 : 0 < N)
    (parent : ∀ v, 0 < v → v < N → ∃ w < v, (w, v) ∈ ndarts raw) (v : Fin (names raw).length) :
    (localEdges (encoded raw) v).length = raw.length := by
  have all : localEdges (encoded raw) v = encoded raw :=
    List.filter_eq_self.mpr fun e _ => by simp [key_eq hn h0 parent e.1 v]
  have len := congrArg List.length (encoded_vals hn)
  rw [List.length_map] at len
  rw [all, len]

theorem faceOrder_of_turns {f : ℕ} (hf : 0 < f) {F : ℕ → ℕ → ℕ} (simple : Simple raw)
    (x y z : ℕ → ℕ) (adj : ∀ v w, (v, w) ∈ ndarts raw → w = x v ∨ w = y v ∨ w = z v)
    (rot : ∀ v < N, TurnsN F v (x v) (y v) (z v)) :
    FaceOrder (faceOf f hf F) (encoded raw) := by
  intro v a b c h
  have nd : [a, b, c].Nodup := h ▸ (darts_nodup hn simple).filter _
  have mem (d : Port (names raw).length) (hd : d ∈ [a, b, c]) :
      d.2.val = x v.val ∨ d.2.val = y v.val ∨ d.2.val = z v.val := by
    rw [← h] at hd
    simp only [atVertex, List.mem_filter, beq_iff_eq] at hd
    have hv := (mem_darts hn).mp hd.1
    rw [show vals d = (v.val, d.2.val) by rw [← hd.2]; rfl] at hv
    exact adj _ _ hv
  have second (d e : Port (names raw).length) (hd : d ∈ [a, b, c]) (he : e ∈ [a, b, c])
      (ne : d ≠ e) : d.2.val ≠ e.2.val := by
    rw [← h] at hd he
    simp only [atVertex, List.mem_filter, beq_iff_eq] at hd he
    intro eq
    exact ne (Prod.ext (hd.2.trans he.2.symm) (Fin.ext eq))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  have ma : a ∈ [a, b, c] := by simp
  have mb : b ∈ [a, b, c] := by simp
  have mc : c ∈ [a, b, c] := by simp
  have hl := length_names hn
  have lift {p l r : Fin (names raw).length} (t : TurnsN F v.val p.val l.val r.val) :
      turns (faceOf f hf F) v p l r :=
    ⟨Fin.ext (congrArg (· % f) t.1), Fin.ext (congrArg (· % f) t.2.1),
      Fin.ext (congrArg (· % f) t.2.2)⟩
  rcases (rot v.val (v.isLt.trans_eq hl)).perm (mem a ma) (mem b mb) (mem c mc)
      (second a b ma mb nd.1.1) (second a c ma mc nd.1.2) (second b c mb mc nd.2.1) with t | t
  · exact Or.inl (lift t)
  · exact Or.inr (lift t)

theorem spherical_of_certificate {f : ℕ} (hf : 0 < f) {F : ℕ → ℕ → ℕ} (simple : Simple raw)
    (x y z : ℕ → ℕ) (adj : ∀ v w, (v, w) ∈ ndarts raw → w = x v ∨ w = y v ∨ w = z v)
    (rot : ∀ v < N, TurnsN F v (x v) (y v) (z v)) (h0 : 0 < N)
    (parent : ∀ v, 0 < v → v < N → ∃ w < v, (w, v) ∈ ndarts raw)
    (euler : N + f = raw.length + 2) (cover : ∀ j < f, ∃ e ∈ ndarts raw, F e.1 e.2 = j)
    (v : Fin (names raw).length) : Spherical (encoded raw) v := by
  refine ⟨f, faceOf f hf F, faceOrder_of_turns hn hf simple x y z adj rot, ?_, ?_⟩
  · rw [localVertices_card hn h0 parent, localEdges_length hn h0 parent]
    exact euler
  · intro j
    obtain ⟨e, he, hF⟩ := cover j.val j.isLt
    have hl := length_names hn
    have ends : e.1 ∈ names raw ∧ e.2 ∈ names raw := by
      rcases List.mem_append.mp he with h | h
      · exact ⟨(names_exact ..).2 ⟨e, h, .inl rfl⟩, (names_exact ..).2 ⟨e, h, .inr rfl⟩⟩
      · obtain ⟨g, hg, eq⟩ := List.mem_map.mp h
        rw [← eq]
        exact ⟨(names_exact ..).2 ⟨g, hg, .inr rfl⟩, (names_exact ..).2 ⟨g, hg, .inl rfl⟩⟩
    let d : Port (names raw).length :=
      (⟨e.1, (lt_of_mem hn ends.1).trans_eq hl.symm⟩, ⟨e.2, (lt_of_mem hn ends.2).trans_eq hl.symm⟩)
    refine ⟨d, (mem_darts hn).mpr he, key_eq hn h0 parent _ _, Fin.ext ?_⟩
    change F e.1 e.2 % f = j.val
    rw [hF, Nat.mod_eq_of_lt j.isLt]

theorem planar_of_certificate {f : ℕ} (hf : 0 < f) {F : ℕ → ℕ → ℕ} (simple : Simple raw)
    (x y z : ℕ → ℕ) (adj : ∀ v w, (v, w) ∈ ndarts raw → w = x v ∨ w = y v ∨ w = z v)
    (rot : ∀ v < N, TurnsN F v (x v) (y v) (z v)) (h0 : 0 < N)
    (parent : ∀ v, 0 < v → v < N → ∃ w < v, (w, v) ∈ ndarts raw)
    (euler : N + f = raw.length + 2) (cover : ∀ j < f, ∃ e ∈ ndarts raw, F e.1 e.2 = j) :
    Planar raw :=
  fun v _ => spherical_of_certificate hn hf simple x y z adj rot h0 parent euler cover v

theorem degree_of_neighbours (simple : Simple raw) (x y z : ℕ → ℕ)
    (adj : ∀ v < N, ∀ w, (v, w) ∈ ndarts raw ↔ (w = x v ∨ w = y v ∨ w = z v))
    (distinct : ∀ v < N, x v ≠ y v ∧ x v ≠ z v ∧ y v ≠ z v) : Degree raw := by
  intro v hv
  have hvN := lt_of_mem hn hv
  have nd := (show (ndarts raw).Nodup from simple).filter (fun e => e.1 == v)
  have eq : ((ndarts raw).filter (fun e => e.1 == v)).toFinset = {(v, x v), (v, y v), (v, z v)} := by
    ext ⟨a, w⟩
    simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      rcases (adj a hvN w).mp h with e | e | e <;> simp [e]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨(adj a hvN _).mpr (.inl rfl), rfl⟩
      · exact ⟨(adj a hvN _).mpr (.inr (.inl rfl)), rfl⟩
      · exact ⟨(adj a hvN _).mpr (.inr (.inr rfl)), rfl⟩
  change ((ndarts raw).filter (fun e => e.1 == v)).length = 3
  obtain ⟨xy, xz, yz⟩ := distinct v hvN
  rw [← List.toFinset_card_of_nodup nd, eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simpa using yz
  · simp [xy, xz]

end

end MostLikelyDelaunay.WitnessRange
