-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.DamageCount

open scoped BigOperators

namespace MostLikelyDelaunay.ObservationMask

variable {B I : Type*} {Q : B → Type*}

noncomputable def sources [Fintype B] [∀ b, Fintype (Q b)]
    (support : ∀ b, Q b → Finset I) (i : I) : Finset (Sigma Q) := by
  classical
  exact ((Finset.univ : Finset B).sigma (fun b => (Finset.univ : Finset (Q b)))).filter
    (fun c => i ∈ support c.1 c.2)

theorem mem_sources [Fintype B] [∀ b, Fintype (Q b)] (support : ∀ b, Q b → Finset I)
    (i : I) (c : Sigma Q) : c ∈ sources support i ↔ i ∈ support c.1 c.2 := by
  classical
  simp [sources]

noncomputable def missing [∀ b, Fintype (Q b)] (large : Finset I) (support : ∀ b, Q b → Finset I)
    (seen : ∀ b, Q b → Option Bool) (b : B) : Finset (Q b) := by
  classical
  exact Finset.univ.filter fun q => (∃ i ∈ large, i ∈ support b q) ∨ seen b q = none

def value (seen : ∀ b, Q b → Option Bool) (b : B) (q : Q b) : Bool := (seen b q).getD false

theorem mem_missing [∀ b, Fintype (Q b)] (large : Finset I) (support : ∀ b, Q b → Finset I)
    (seen : ∀ b, Q b → Option Bool) (b : B) (q : Q b) :
    q ∈ missing large support seen b ↔ (∃ i ∈ large, i ∈ support b q) ∨ seen b q = none := by
  classical
  simp [missing]

theorem outside [∀ b, Fintype (Q b)] (large : Finset I) (support : ∀ b, Q b → Finset I)
    (seen : ∀ b, Q b → Option Bool) (b : B) (q : Q b) (h : q ∉ missing large support seen b) :
    seen b q = some (value seen b q) ∧ ∀ i ∈ large, i ∉ support b q := by
  have no := mt (mem_missing large support seen b q).2 h
  constructor
  · cases eq : seen b q with
    | none => exact (no (Or.inr eq)).elim
    | some s => simp [value,eq]
  · intro i hi hsup
    exact no (Or.inl ⟨i,hi,hsup⟩)

theorem outside_locality [∀ b, Fintype (Q b)] {X Y : Type*} (large : Finset I)
    (support : ∀ b, Q b → Finset I) (seen : ∀ b, Q b → Option Bool)
    (test : ∀ b, (I → X) → Q b → Y)
    (depends : ∀ b q x y, (∀ i ∈ support b q, x i = y i) → test b x q = test b y q)
    (b : B) (q : Q b) (hq : q ∉ missing large support seen b) (x y : I → X)
    (eq : ∀ i, i ∉ large → x i = y i) : test b x q = test b y q := by
  apply depends b q x y
  intro i hi
  exact eq i (fun hl => (outside large support seen b q hq).2 i hl hi)

theorem counts [Fintype B] [DecidableEq B] [∀ b, Fintype (Q b)]
    (large : Finset I) (support : ∀ b, Q b → Finset I) (seen : ∀ b, Q b → Option Bool)
    (loc : Sigma Q → LatticePacking.Grid) (hinj : Function.Injective loc)
    (separated : ∀ c d : Sigma Q, c.1 ≠ d.1 →
      16 ≤ LatticePacking.sqdist (LatticePacking.centre (loc c)) (LatticePacking.centre (loc d)))
    (single_site : ∀ i ∈ large, (sources support i).card ≤ 2)
    (single_block : ∀ i ∈ large, ∀ c ∈ sources support i, ∀ d ∈ sources support i, c.1 = d.1)
    (position : I → LatticePacking.Point)
    (witness : ∀ b q, seen b q = none → (∀ i ∈ large, i ∉ support b q) →
      ∃ i ∈ large, LatticePacking.reaches (position i) (loc ⟨b,q⟩)) :
    (∑ b, (missing large support seen b).card) ≤ 4*large.card ∧
    (Finset.univ.filter fun b => 0 < (missing large support seen b).card).card ≤ 2*large.card := by
  classical
  let M := missing large support seen
  let U := (Finset.univ : Finset B).sigma M
  have cov (c : Sigma Q) (hc : c ∈ U) :
      ∃ i ∈ large, c ∈ sources support i ∨ LatticePacking.reaches (position i) (loc c) := by
    have hm : c.2 ∈ M c.1 := (Finset.mem_sigma.mp hc).2
    by_cases touch : ∃ i ∈ large, i ∈ support c.1 c.2
    · obtain ⟨i,hi,inSup⟩ := touch
      exact ⟨i,hi,Or.inl ((mem_sources support i c).2 inSup)⟩
    · have none := ((mem_missing large support seen ..).1 hm).resolve_left touch
      obtain ⟨i,hi,near⟩ := witness c.1 c.2 none (fun i hi hs => touch ⟨i,hi,hs⟩)
      exact ⟨i,hi,Or.inr near⟩
  have bounds := DamageCount.bounds large U loc hinj Sigma.fst separated (sources support)
    position single_site single_block cov
  have card : U.card = ∑ b, (M b).card := Finset.card_sigma ..
  have blocks : U.image Sigma.fst = Finset.univ.filter (fun b => 0 < (M b).card) := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.card_pos]
    constructor
    · intro hb
      obtain ⟨⟨c,q⟩,hu,hc⟩ := Finset.mem_image.mp hb
      change c = b at hc
      subst b
      exact ⟨q,(Finset.mem_sigma.mp hu).2⟩
    · rintro ⟨q,hq⟩
      exact Finset.mem_image.mpr ⟨⟨b,q⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hq⟩,rfl⟩
  rw [card,blocks] at bounds
  exact bounds

end MostLikelyDelaunay.ObservationMask
