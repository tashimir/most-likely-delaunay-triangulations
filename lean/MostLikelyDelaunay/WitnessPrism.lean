-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.WitnessRange
import MostLikelyDelaunay.MachineModel

namespace MostLikelyDelaunay.WitnessPrism
open GridEdgeListProducer GridSparseLabels SingleConstruction WitnessRange
open ClassesEncoding

variable (k : ℕ)

def outerPath : List Arc := (List.range (k+2)).map fun i => (2*i, 2*i+2)

def innerPath : List Arc := (List.range (k+2)).map fun i => (2*i+1, 2*i+3)

def spokes : List Arc := (List.range (k+3)).map fun i => (2*i, 2*i+1)

def cycles : List Arc := outerPath k ++ [(2*k+4, 0)] ++ innerPath k ++ [(2*k+5, 1)]

def prism : List Arc := cycles k ++ spokes k

def Edge (u w : ℕ) : Prop :=
  (u % 2 = 0 ∧ w = u + 2 ∧ u < 2*k+4) ∨ (u = 2*k+4 ∧ w = 0) ∨
  (u % 2 = 1 ∧ w = u + 2 ∧ u < 2*k+5) ∨ (u = 2*k+5 ∧ w = 1) ∨
  (u % 2 = 0 ∧ w = u + 1 ∧ u < 2*k+6)

variable {k}

theorem mem_outerPath {u w : ℕ} : (u, w) ∈ outerPath k ↔ u % 2 = 0 ∧ w = u + 2 ∧ u < 2*k+4 := by
  simp only [outerPath, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    omega
  · rintro ⟨h, rfl, hu⟩
    exact ⟨u/2, by omega, by omega, by omega⟩

theorem mem_innerPath {u w : ℕ} : (u, w) ∈ innerPath k ↔ u % 2 = 1 ∧ w = u + 2 ∧ u < 2*k+5 := by
  simp only [innerPath, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    omega
  · rintro ⟨h, rfl, hu⟩
    exact ⟨u/2, by omega, by omega, by omega⟩

theorem mem_spokes {u w : ℕ} : (u, w) ∈ spokes k ↔ u % 2 = 0 ∧ w = u + 1 ∧ u < 2*k+6 := by
  simp only [spokes, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    omega
  · rintro ⟨h, rfl, hu⟩
    exact ⟨u/2, by omega, by omega, by omega⟩

theorem mem_cycles {u w : ℕ} : (u, w) ∈ cycles k ↔
    (u % 2 = 0 ∧ w = u + 2 ∧ u < 2*k+4) ∨ (u = 2*k+4 ∧ w = 0) ∨
    (u % 2 = 1 ∧ w = u + 2 ∧ u < 2*k+5) ∨ (u = 2*k+5 ∧ w = 1) := by
  simp only [cycles, List.mem_append, List.mem_singleton, Prod.mk.injEq, mem_outerPath,
    mem_innerPath, or_assoc]

theorem mem_prism {u w : ℕ} : (u, w) ∈ prism k ↔ Edge k u w := by
  simp only [prism, Edge, List.mem_append, mem_cycles, mem_spokes, or_assoc]

theorem mem_ndarts {u w : ℕ} : (u, w) ∈ ndarts (prism k) ↔ Edge k u w ∨ Edge k w u := by
  rw [ndarts, List.mem_append, mem_prism]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    have ee : e = (w, u) := by simpa using congrArg Prod.swap eq
    rw [ee, mem_prism] at he
    exact he
  · intro h
    exact List.mem_map.mpr ⟨(w, u), mem_prism.mpr h, rfl⟩

private theorem spokes_flat (m : ℕ) :
    ((List.range m).map fun i => ((2*i, 2*i+1) : Arc)).flatMap (fun p : Arc => [p.1, p.2]) =
      List.range (2*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, ih,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.range_succ, List.range_succ]
    simp

private theorem dedup_of_subset {X Y : List ℕ} (sub : ∀ a ∈ X, a ∈ Y) (nd : Y.Nodup) :
    (X ++ Y).dedup = Y := by
  induction X with
  | nil => exact nd.dedup
  | cons a X ih =>
    rw [List.cons_append, List.dedup_cons_of_mem (List.mem_append_right _ (sub a List.mem_cons_self)),
      ih (fun b hb => sub b (List.mem_cons_of_mem _ hb))]

theorem names_prism : names (prism k) = List.range (2*k+6) := by
  unfold names prism
  rw [List.flatMap_append, spokes, spokes_flat, show 2 * (k + 3) = 2 * k + 6 by ring]
  apply dedup_of_subset _ List.nodup_range
  intro a ha
  obtain ⟨⟨u, w⟩, he, ha⟩ := List.mem_flatMap.mp ha
  have := mem_cycles.mp he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rw [List.mem_range]
  omega

theorem nodup_prism : (prism k).Nodup := by
  have o : (outerPath k).Nodup :=
    List.Nodup.map (fun a b h => by simp only [Prod.mk.injEq] at h; omega) List.nodup_range
  have i : (innerPath k).Nodup :=
    List.Nodup.map (fun a b h => by simp only [Prod.mk.injEq] at h; omega) List.nodup_range
  have s : (spokes k).Nodup :=
    List.Nodup.map (fun a b h => by simp only [Prod.mk.injEq] at h; omega) List.nodup_range
  unfold prism cycles
  refine List.Nodup.append (List.Nodup.append (List.Nodup.append (List.Nodup.append o
    (List.nodup_singleton _) ?_) i ?_) (List.nodup_singleton _) ?_) s ?_
  all_goals
    intro ⟨u, w⟩ h1 h2
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, mem_outerPath, mem_innerPath,
      mem_spokes] at h1 h2
    omega

theorem simple : Simple (prism k) := by
  refine List.Nodup.append nodup_prism (nodup_prism.map Prod.swap_injective) ?_
  intro ⟨u, w⟩ h1 h2
  rw [mem_prism] at h1
  obtain ⟨e, he, eq⟩ := List.mem_map.mp h2
  have ee : e = (w, u) := by simpa using congrArg Prod.swap eq
  rw [ee, mem_prism] at he
  unfold Edge at h1 he
  omega

variable (k)

def nbrX (v : ℕ) : ℕ := if v % 2 = 0 then (if v = 0 then 2*k+4 else v - 2) else v - 1

def nbrY (v : ℕ) : ℕ := if v % 2 = 0 then v + 1 else (if v = 1 then 2*k+5 else v - 2)

def nbrZ (v : ℕ) : ℕ :=
  if v % 2 = 0 then (if v = 2*k+4 then 0 else v + 2) else (if v = 2*k+5 then 1 else v + 2)

def faceLabel (u w : ℕ) : ℕ :=
  if u % 2 = 0 then
    if w % 2 = 0 then (if w = u + 2 ∨ (u = 2*k+4 ∧ w = 0) then u/2 else k+3)
    else (if u = 0 then k+2 else u/2 - 1)
  else
    if w % 2 = 0 then u/2
    else (if w = u + 2 ∨ (u = 2*k+5 ∧ w = 1) then k+4 else w/2)

variable {k}

local macro "edge_pick" : tactic => `(tactic| first
  | exact .inl (.inl ⟨by omega, by omega, by omega⟩)
  | exact .inl (.inr (.inl ⟨by omega, by omega⟩))
  | exact .inl (.inr (.inr (.inl ⟨by omega, by omega, by omega⟩)))
  | exact .inl (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))
  | exact .inl (.inr (.inr (.inr (.inr ⟨by omega, by omega, by omega⟩))))
  | exact .inr (.inl ⟨by omega, by omega, by omega⟩)
  | exact .inr (.inr (.inl ⟨by omega, by omega⟩))
  | exact .inr (.inr (.inr (.inl ⟨by omega, by omega, by omega⟩)))
  | exact .inr (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))
  | exact .inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, by omega⟩)))))

local macro "neighbour_pick" : tactic => `(tactic| first
  | (left; unfold nbrX; (repeat' split) <;> omega)
  | (right; left; unfold nbrY; (repeat' split) <;> omega)
  | (right; right; unfold nbrZ; (repeat' split) <;> omega))

theorem adj (v w : ℕ) (h : (v, w) ∈ ndarts (prism k)) : w = nbrX k v ∨ w = nbrY k v ∨ w = nbrZ k v := by
  rcases mem_ndarts.mp h with e | e <;> unfold Edge at e <;>
    rcases e with ⟨a, rfl, c⟩ | ⟨rfl, rfl⟩ | ⟨a, rfl, c⟩ | ⟨rfl, rfl⟩ | ⟨a, rfl, c⟩ <;> neighbour_pick

theorem adj_iff (v : ℕ) (hv : v < 2*k+6) (w : ℕ) :
    (v, w) ∈ ndarts (prism k) ↔ (w = nbrX k v ∨ w = nbrY k v ∨ w = nbrZ k v) := by
  refine ⟨adj v w, fun h => mem_ndarts.mpr ?_⟩
  unfold Edge
  rcases h with rfl | rfl | rfl
  · unfold nbrX; (repeat' split) <;> edge_pick
  · unfold nbrY; (repeat' split) <;> edge_pick
  · unfold nbrZ; (repeat' split) <;> edge_pick

theorem distinct (v : ℕ) (_ : v < 2*k+6) :
    nbrX k v ≠ nbrY k v ∧ nbrX k v ≠ nbrZ k v ∧ nbrY k v ≠ nbrZ k v := by
  unfold nbrX nbrY nbrZ
  refine ⟨?_, ?_, ?_⟩ <;> (repeat' split) <;> omega

private theorem outer_first : TurnsN (faceLabel k) 0 (2*k+4) 1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold faceLabel; repeat' split) <;> omega

private theorem outer_last : TurnsN (faceLabel k) (2*k+4) (2*k+2) (2*k+5) 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold faceLabel; repeat' split) <;> omega

private theorem outer_mid {v : ℕ} (h : v % 2 = 0) (a : 0 < v) (b : v < 2*k+4) :
    TurnsN (faceLabel k) v (v-2) (v+1) (v+2) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold faceLabel; repeat' split) <;> omega

private theorem inner_first : TurnsN (faceLabel k) 1 0 (2*k+5) 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold faceLabel; repeat' split) <;> omega

private theorem inner_last : TurnsN (faceLabel k) (2*k+5) (2*k+4) (2*k+3) 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold faceLabel; repeat' split) <;> omega

private theorem inner_mid {v : ℕ} (h : v % 2 = 1) (a : 1 < v) (b : v < 2*k+5) :
    TurnsN (faceLabel k) v (v-1) (v-2) (v+2) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold faceLabel; repeat' split) <;> omega

theorem rotation (v : ℕ) (hv : v < 2*k+6) :
    TurnsN (faceLabel k) v (nbrX k v) (nbrY k v) (nbrZ k v) := by
  rcases Nat.mod_two_eq_zero_or_one v with h | h
  · by_cases a : v = 0
    · subst a
      rw [nbrX, nbrY, nbrZ, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left rfl,
        ite_eq_right (by omega : ¬(0:ℕ) = 2*k+4)]
      exact outer_first
    · by_cases b : v = 2*k+4
      · subst b
        rw [nbrX, nbrY, nbrZ, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_right a,
          ite_eq_left (rfl : 2*k+4 = 2*k+4), show 2*k+4-2 = 2*k+2 by omega,
          show 2*k+4+1 = 2*k+5 by omega]
        exact outer_last
      · rw [nbrX, nbrY, nbrZ, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_right a,
          ite_eq_right b]
        exact outer_mid h (by omega) (by omega)
  · have h' : ¬ v % 2 = 0 := by omega
    by_cases a : v = 1
    · subst a
      rw [nbrX, nbrY, nbrZ, ite_eq_right h', ite_eq_right h', ite_eq_right h', ite_eq_left rfl,
        ite_eq_right (by omega : ¬(1:ℕ) = 2*k+5)]
      exact inner_first
    · by_cases b : v = 2*k+5
      · subst b
        rw [nbrX, nbrY, nbrZ, ite_eq_right h', ite_eq_right h', ite_eq_right h', ite_eq_right a,
          ite_eq_left (rfl : 2*k+5 = 2*k+5), show 2*k+5-1 = 2*k+4 by omega,
          show 2*k+5-2 = 2*k+3 by omega]
        exact inner_last
      · rw [nbrX, nbrY, nbrZ, ite_eq_right h', ite_eq_right h', ite_eq_right h', ite_eq_right a,
          ite_eq_right b]
        exact inner_mid h (by omega) (by omega)

theorem parent (v : ℕ) (pos : 0 < v) (hv : v < 2*k+6) : ∃ w < v, (w, v) ∈ ndarts (prism k) := by
  rcases Nat.mod_two_eq_zero_or_one v with h | h
  · exact ⟨v - 2, by omega, mem_ndarts.mpr (.inl (.inl ⟨by omega, by omega, by omega⟩))⟩
  · exact ⟨v - 1, by omega,
      mem_ndarts.mpr (.inl (.inr (.inr (.inr (.inr ⟨by omega, by omega, by omega⟩)))))⟩

theorem cover (j : ℕ) (hj : j < k+5) : ∃ e ∈ ndarts (prism k), faceLabel k e.1 e.2 = j := by
  by_cases h : j ≤ k+2
  · refine ⟨(2*j+1, 2*j),
      mem_ndarts.mpr (.inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, by omega⟩))))), ?_⟩
    change faceLabel k (2*j+1) (2*j) = j
    unfold faceLabel
    (repeat' split) <;> omega
  · by_cases h' : j = k+3
    · refine ⟨(2, 0), mem_ndarts.mpr (.inr (.inl ⟨by omega, by omega, by omega⟩)), ?_⟩
      change faceLabel k 2 0 = j
      unfold faceLabel
      (repeat' split) <;> omega
    · refine ⟨(1, 3), mem_ndarts.mpr (.inl (.inr (.inr (.inl ⟨by omega, by omega, by omega⟩)))), ?_⟩
      change faceLabel k 1 3 = j
      unfold faceLabel
      (repeat' split) <;> omega

theorem length_prism : (prism k).length = 3*k+9 := by
  simp only [prism, cycles, outerPath, innerPath, spokes, List.length_append, List.length_map,
    List.length_range, List.length_singleton]
  omega

variable (k)

theorem degree : Degree (prism k) :=
  degree_of_neighbours names_prism simple (nbrX k) (nbrY k) (nbrZ k) adj_iff distinct

theorem spherical (v : Fin (names (prism k)).length) :
    BitGridInputEmbedding.Spherical (encoded (prism k)) v :=
  spherical_of_certificate names_prism (f := k+5) (by omega) simple (nbrX k) (nbrY k) (nbrZ k) adj
    rotation (by omega) parent (by rw [length_prism]; omega) cover v

theorem planar : Planar (prism k) := fun v _ => spherical k v

theorem cubic : (∀ v, (PlaneEmbeddingForest.atVertex (encoded (prism k)) v).length = 3) ∧
    (PlaneEmbeddingForest.darts (encoded (prism k))).Nodup :=
  cubic_of_degree names_prism (degree k) simple

open PlaneEmbeddingInput PlaneEmbeddingChords in

theorem computed_rotation (v : Fin (names (prism k)).length) :
    ∃ P r, BitGridInputEmbedding.rotation (encoded (prism k)) v = some (P, r) ∧
      (blocks (encoded (prism k)))[v] = some P ∧
      (terminalPairs P (encoded (prism k)) v).Pairwise
        (fun e h => alternates (rooted P) r e h = false) :=
  BitGridInputEmbedding.rotation_correct _ v (cubic k).1 (cubic k).2 (spherical k v)

def graph : GraphShape.Graph := ⟨prism k, degree k, simple, planar k⟩

theorem legal (t : ℕ) : Legal (encode (prism k) t) := by
  unfold Legal
  rw [round_trip]
  exact ⟨degree k, simple, planar k⟩

theorem size : (names (graph k).raw).length = 2*k+6 ∧ (graph k).raw.length = 3*k+9 :=
  ⟨by change (names (prism k)).length = _; rw [names_prism, List.length_range], length_prism⟩

theorem graph_injective : Function.Injective graph := fun a b h => by
  have := congrArg (fun g : GraphShape.Graph => g.raw.length) h
  simp only [(size a).2, (size b).2] at this
  omega

end MostLikelyDelaunay.WitnessPrism
