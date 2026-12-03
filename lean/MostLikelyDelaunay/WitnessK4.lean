-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.WitnessFaces
import MostLikelyDelaunay.MachineModel
import MostLikelyDelaunay.OneCallDecision
import MostLikelyDelaunay.EmptyMachine

namespace MostLikelyDelaunay.WitnessK4
open GridEdgeListProducer GridSparseLabels PlaneEmbeddingForest PlaneEmbeddingPorts
open PlaneEmbeddingHandshake BitGridInputEmbedding SingleConstruction ClassesEncoding
open WitnessFaces

def raw : List Arc := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

theorem names_raw : names raw = [0,1,2,3] := by decide

theorem degree : Degree raw := by unfold Degree; decide

theorem simple : Simple raw := by unfold Simple; decide

def faceOf : ℕ → ℕ → Fin 4
  | 1, 2 => 0 | 2, 3 => 0 | 3, 1 => 0
  | 0, 3 => 1 | 3, 2 => 1 | 2, 0 => 1
  | 0, 1 => 2 | 1, 3 => 2 | 3, 0 => 2
  | 0, 2 => 3 | 2, 1 => 3 | 1, 0 => 3
  | _, _ => 0

def face {n : ℕ} (d : Port n) : Fin 4 := faceOf d.1.val d.2.val

theorem faceOrder : PlaneEmbeddingOrient.FaceOrder face (encoded raw) :=
  faceOrder_of_check _ _ (by decide)

theorem spherical (v : Fin (names raw).length) : Spherical (encoded raw) v :=
  ⟨4, face, faceOrder, by revert v; decide, by revert v; decide⟩

theorem planar : Planar raw := fun v _ => spherical v

theorem cubic : (∀ v, (atVertex (encoded raw) v).length = 3) ∧ (darts (encoded raw)).Nodup :=
  ⟨by decide, by decide⟩

open PlaneEmbeddingInput PlaneEmbeddingChords in

theorem computed_rotation (v : Fin (names raw).length) :
    ∃ P r, BitGridInputEmbedding.rotation (encoded raw) v = some (P, r) ∧
      (blocks (encoded raw))[v] = some P ∧
      (terminalPairs P (encoded raw) v).Pairwise (fun e h => alternates (rooted P) r e h = false) :=
  BitGridInputEmbedding.rotation_correct _ v cubic.1 cubic.2 (spherical v)

def graph : GraphShape.Graph := ⟨raw, degree, simple, planar⟩

theorem legal (k : ℕ) : Legal (encode raw k) := by
  unfold Legal
  rw [round_trip]
  exact ⟨degree, simple, planar⟩

theorem decode_encode (k : ℕ) : (decode (encode raw k)).val = (raw, k) := round_trip raw k

theorem independent_card {U : Finset ℕ} (h : Original.independent raw U) : U.card ≤ 1 := by
  by_contra big
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le big)
  have pairs : ∀ a ∈ names raw, ∀ b ∈ names raw, a ≠ b →
      ∃ e ∈ raw, (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) := by decide
  obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := pairs a (h.1 a ha) b (h.1 b hb) hab
  · exact h.2 e he ⟨h1 ▸ ha, h2 ▸ hb⟩
  · exact h.2 e he ⟨h1 ▸ hb, h2 ▸ ha⟩

theorem maximum_zero : Original.maximum raw {0} := by
  have noLoop : ∀ e ∈ raw, ¬(e.1 = 0 ∧ e.2 = 0) := by decide
  have mem : (0 : ℕ) ∈ names raw := by decide
  refine ⟨⟨fun v hv => (Finset.mem_singleton.mp hv) ▸ mem, fun e he hin => noLoop e he ?_⟩,
    fun U hU => (independent_card hU).trans (Finset.card_singleton 0).ge⟩
  exact ⟨Finset.mem_singleton.mp hin.1, Finset.mem_singleton.mp hin.2⟩

theorem yes_iff (k : ℕ) : Verify.Yes raw k ↔ k ≤ 1 := by
  constructor
  · rintro ⟨U, ind, card⟩
    exact card.trans (independent_card ind)
  · intro hk
    exact ⟨{0}, maximum_zero.1, hk.trans (Finset.card_singleton 0).ge⟩

theorem input_yes_iff (k : ℕ) : OneCallDecision.yes ((graph, k) : Input) ↔ k ≤ 1 := yes_iff k

theorem yes_one : OneCallDecision.yes ((graph, 1) : Input) := (input_yes_iff 1).2 le_rfl

theorem not_yes_two : ¬ OneCallDecision.yes ((graph, 2) : Input) := fun h =>
  absurd ((input_yes_iff 2).1 h) (by decide)

def constantMap (k : ℕ) : MachineModel.MapCode :=
  ⟨EmptyMachine.fixed (encode raw k), fun w => by
    change Legal (WordMachine.execute (EmptyMachine.fixed (encode raw k)) w []).val
    rw [EmptyMachine.fixed_ok]
    exact legal k⟩

theorem constantMap_word (k : ℕ) (x : WordMachine.Word) :
    ((WordKernel.wordMap (constantMap k).val).run x).val = encode raw k :=
  EmptyMachine.fixed_ok _ _ _

theorem constantMap_run (k : ℕ) (x : WordMachine.Word) :
    (((MachineModel.basis.toGraph (constantMap k)).run x).val.1.raw,
      ((MachineModel.basis.toGraph (constantMap k)).run x).val.2) = (raw, k) := by
  have e : MachineModel.basis.toGraph (constantMap k) =
      toGraph (WordKernel.wordMap (constantMap k).val) (constantMap k).property := rfl
  rw [e, graph_data, constantMap_word, round_trip]

theorem constantMap_yes_iff (k : ℕ) (x : WordMachine.Word) :
    OneCallDecision.yes ((MachineModel.basis.toGraph (constantMap k)).run x).val ↔ k ≤ 1 := by
  have h := constantMap_run k x
  simp only [Prod.mk.injEq] at h
  change Verify.Yes _ _ ↔ _
  rw [h.1, h.2]
  exact yes_iff k

theorem constantMap_languages (x : WordMachine.Word) :
    (x ∈ (Set.univ : Classes.Language) ↔
      OneCallDecision.yes ((MachineModel.basis.toGraph (constantMap 1)).run x).val) ∧
    (x ∈ (∅ : Classes.Language) ↔
      OneCallDecision.yes ((MachineModel.basis.toGraph (constantMap 2)).run x).val) := by
  rw [constantMap_yes_iff, constantMap_yes_iff]
  exact ⟨iff_of_true trivial le_rfl, iff_of_false (fun h => h) (by decide)⟩

end MostLikelyDelaunay.WitnessK4
