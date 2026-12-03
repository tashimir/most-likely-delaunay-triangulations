-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.LinearDecoding

namespace MostLikelyDelaunay.ReadDecoder

def cellSign (present : Bool → Bool → Bool) : Option Bool :=
  match present true false || present true true, present false false || present false true with
  | true, false => some true
  | false, true => some false
  | _, _ => none

theorem cellSign_eq (f : Bool → Bool → Bool) (s : Bool) :
    cellSign f = some s ↔ ((f s false || f s true) = true ∧ (f (!s) false || f (!s) true) = false) := by
  cases s <;> cases h₁ : f false false <;> cases h₂ : f false true <;>
    cases h₃ : f true false <;> cases h₄ : f true true <;> simp [cellSign,h₁,h₂,h₃,h₄]

def readBlock {Q : Type*} [Fintype Q] (f : Q → Bool → Bool → Bool) : Option (Q → Bool) :=
  if ∀ q, (cellSign (f q)).isSome then some fun q => (cellSign (f q)).getD false else none

theorem readBlock_eq {Q : Type*} [Fintype Q] (f : Q → Bool → Bool → Bool) (s : Q → Bool) :
    readBlock f = some s ↔ ∀ q, cellSign (f q) = some (s q) := by
  unfold readBlock
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · rintro rfl q
      cases z : cellSign (f q) with
      | none => simpa [z] using h q
      | some _ => simp [z]
    · intro hz
      funext q
      simp [hz q]
  · rename_i h
    constructor
    · simp
    · intro hz
      exact (h fun q => by simp [hz q]).elim

def candidate {V E : Type*} [Fintype V] [DecidableEq V] {C : V → Type*} [∀ v, Fintype (C v)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ∀ v, C v) (read : Option (Sigma C ⊕ E → Bool)) :
    Option (Finset V) :=
  read.bind fun s =>
    let S := LinearDecoding.selected d s
    if (∀ v q, s (.inl ⟨v,q⟩) = s (.inl ⟨v,d v⟩)) ∧
       (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) then some S else none

private theorem safe {V E : Type*} [Fintype V] [DecidableEq V] {C : V → Type*} [∀ v, Fintype (C v)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ∀ v, C v) {r : Option (Sigma C ⊕ E → Bool)}
    {S : Finset V} (h : candidate G d r = some S) : Score.Independent G S := by
  cases r with
  | none => simp [candidate] at h
  | some s =>
    unfold candidate at h
    simp only [Option.bind_some] at h
    split at h
    · rename_i hh
      cases h
      exact hh.2
    · contradiction

private theorem keeps {V E : Type*} [Fintype V] [DecidableEq V] {C : V → Type*} [∀ v, Fintype (C v)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ∀ v, C v)
    {s : Sigma C ⊕ E → Bool} (h : LinearDecoding.correct G d s) :
    candidate G d (some s) = some (LinearDecoding.selected d s) := by
  unfold candidate
  simp only [Option.bind_some]
  split
  · rfl
  · rename_i nope
    exact (nope ⟨h.1,h.2.1⟩).elim

def largest {V : Type*} : List (Finset V) → Finset V
  | [] => ∅
  | x::xs =>
    let y := largest xs
    if y.card ≤ x.card then x else y

private theorem largest_spec {V : Type*} (G : SimpleGraph V) (xs : List (Finset V))
    (safeList : ∀ S ∈ xs, Score.Independent G S) :
    Score.Independent G (largest xs) ∧ ∀ S ∈ xs, S.card ≤ (largest xs).card := by
  induction xs with
  | nil => simp [largest,Score.Independent]
  | cons x xs ih =>
    obtain ⟨hy,hdom⟩ := ih (fun S h => safeList S (List.mem_cons_of_mem x h))
    have hx := safeList x List.mem_cons_self
    simp only [largest]
    split
    · rename_i h
      refine ⟨hx,?_⟩
      intro S hs
      rcases List.mem_cons.mp hs with rfl | ht
      · exact le_rfl
      · exact (hdom S ht).trans h
    · rename_i h
      refine ⟨hy,?_⟩
      intro S hs
      rcases List.mem_cons.mp hs with rfl | ht
      · exact le_of_not_ge h
      · exact hdom S ht

variable {V B : Type*} [Fintype V] [DecidableEq V] {C : B → V → Type*} {E : B → Type*}
    [∀ b v, Fintype (C b v)]

def decode (G : SimpleGraph V) [DecidableRel G.Adj] (order : List B)
    (d : (b : B) → (v : V) → C b v) (read : (b : B) → Option (Sigma (C b) ⊕ E b → Bool)) : Finset V :=
  largest (order.filterMap fun b => candidate G (d b) (read b))

theorem maximum_of_read (G : SimpleGraph V) [DecidableRel G.Adj] (order : List B)
    (d : (b : B) → (v : V) → C b v) (read : (b : B) → Option (Sigma (C b) ⊕ E b → Bool))
    {b : B} (hb : b ∈ order) {s : Sigma (C b) ⊕ E b → Bool}
    (hs : read b = some s) (good : LinearDecoding.correct G (d b) s) :
    Score.MaximumIndependent G (decode G order d read) := by
  let xs := order.filterMap fun i => candidate G (d i) (read i)
  have valid (S : Finset V) (h : S ∈ xs) : Score.Independent G S := by
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp h
    exact safe G (d i) hi
  obtain ⟨out,dom⟩ := largest_spec G xs valid
  have member : LinearDecoding.selected (d b) s ∈ xs :=
    List.mem_filterMap.mpr ⟨b,hb,by rw [hs]; exact keeps G (d b) good⟩
  exact ⟨out,fun T hT => (good.2.2 T hT).trans (dom _ member)⟩

theorem incorrect_of_failure (G : SimpleGraph V) [DecidableRel G.Adj] (order : List B)
    (d : (b : B) → (v : V) → C b v) (read : (b : B) → Option (Sigma (C b) ⊕ E b → Bool))
    (failure : ¬ Score.MaximumIndependent G (decode G order d read))
    {b : B} (hb : b ∈ order) {s : Sigma (C b) ⊕ E b → Bool} (hs : read b = some s) :
    ¬ LinearDecoding.correct G (d b) s :=
  fun h => failure (maximum_of_read G order d read hb hs h)

def labelledFace {L : Type*} [DecidableEq L] (q : Fin 4 → L) (ac side : Bool) : Finset L :=
  match ac,side with
  | true,false => {q 0,q 1,q 2}
  | true,true => {q 0,q 2,q 3}
  | false,false => {q 0,q 1,q 3}
  | false,true => {q 1,q 2,q 3}

def faceTable {L Q : Type*} [DecidableEq L] (T : Finset (Finset L))
    (vertices : Q → Fin 4 → L) (signAC : Q → Bool) (q : Q) (s side : Bool) : Bool :=
  decide (labelledFace (vertices q) (s == signAC q) side ∈ T)

theorem read_faces {L Q : Type*} [DecidableEq L] [Fintype Q] (T : Finset (Finset L))
    (vertices : Q → Fin 4 → L) (signAC s : Q → Bool)
    (survives : ∀ q, ∃ side, labelledFace (vertices q) (s q == signAC q) side ∈ T)
    (consistent : ∀ q side, labelledFace (vertices q) ((!s q) == signAC q) side ∉ T) :
    readBlock (faceTable T vertices signAC) = some s := by
  apply (readBlock_eq ..).2
  intro q
  apply (cellSign_eq ..).2
  constructor
  · obtain ⟨side,h⟩ := survives q
    cases side <;> simp [faceTable,h]
  · simp [faceTable,consistent]

def decodeFaces {L : Type*} [DecidableEq L] [∀ b, Fintype (E b)] (T : Finset (Finset L))
    (G : SimpleGraph V) [DecidableRel G.Adj] (order : List B) (d : (b : B) → (v : V) → C b v)
    (vertices : (b : B) → Sigma (C b) ⊕ E b → Fin 4 → L)
    (signAC : (b : B) → Sigma (C b) ⊕ E b → Bool) : Finset V :=
  decode G order d (fun b => readBlock (faceTable T (vertices b) (signAC b)))

theorem maximum_of_determined {L : Type*} [DecidableEq L] [∀ b, Fintype (E b)] (T : Finset (Finset L))
    (G : SimpleGraph V) [DecidableRel G.Adj] (order : List B) (d : (b : B) → (v : V) → C b v)
    (vertices : (b : B) → Sigma (C b) ⊕ E b → Fin 4 → L)
    (signAC : (b : B) → Sigma (C b) ⊕ E b → Bool)
    {b : B} (hb : b ∈ order) {s : Sigma (C b) ⊕ E b → Bool}
    (survives : ∀ q, ∃ side, labelledFace (vertices b q) (s q == signAC b q) side ∈ T)
    (consistent : ∀ q side, labelledFace (vertices b q) ((!s q) == signAC b q) side ∉ T)
    (good : LinearDecoding.correct G (d b) s) :
    Score.MaximumIndependent G (decodeFaces T G order d vertices signAC) :=
  maximum_of_read G order d _ hb (read_faces T (vertices b) (signAC b) s survives consistent) good

end MostLikelyDelaunay.ReadDecoder
