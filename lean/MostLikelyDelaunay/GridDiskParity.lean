-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridFaceContraction

namespace MostLikelyDelaunay.GridDiskParity

open SimpleGraph

theorem forest_rigidity {V : Type*} [Fintype V] (T : SimpleGraph V) (forest : T.IsAcyclic)
    (marked : V → V → Prop) (inTree : ∀ u v, marked u v → T.Adj u v)
    (another : ∀ u v, marked u v → ∃ w,w≠u ∧ marked v w) :
    ∀ u v, ¬marked u v := by
  classical
  intro u v m
  let D := {p : V × V // marked p.1 p.2}
  let after (p : D) := Classical.choose (another p.val.1 p.val.2 p.property)
  have spec (p : D) : after p ≠ p.val.1 ∧ marked p.val.2 (after p) := Classical.choose_spec (another p.val.1 p.val.2 p.property)
  let next (p : D) : D := ⟨(p.val.2,after p),(spec p).2⟩
  let d : D := ⟨(u,v),m⟩
  let atD (i : ℕ) := next^[i] d
  let vertex (i : ℕ) := (atD i).val.1
  have head (i : ℕ) : vertex (i+1)=(atD i).val.2 := by
    simp only [vertex,atD,Function.iterate_succ_apply']; rfl
  have later (i : ℕ) : vertex (i+2)=after (atD i) := by
    rw [head]; simp only [atD,Function.iterate_succ_apply']; rfl
  have live (i : ℕ) : marked (vertex i) (vertex (i+1)) := by rw [head]; exact (atD i).property
  obtain ⟨i,_,stops⟩ := GridFaceContraction.leaves_forest T forest vertex (fun i eq => by
    rcases Sym2.eq_iff.mp eq with z|z
    · exact (inTree _ _ (live i)).ne z.1
    · exact (spec (atD i)).1 (by rw [←later]; exact z.1.symm))
  exact stops (inTree _ _ (live i))

def parity {E : Type*} (w : E → Bool) : List E → Bool
  | [] => false
  | e::es => xor (w e) (parity w es)

private theorem zero {E : Type*} {w : E → Bool} {xs : List E} (h : ∀ e∈xs,w e=false) :
    parity w xs=false := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [parity,h a (by simp),ih (fun e he => h e (by simp [he]))]; rfl

private theorem single {E : Type*} [DecidableEq E] (w : E → Bool) {xs : List E}
    (nd : xs.Nodup) {e : E} (mem : e∈xs) (v : w e=true) (only : ∀ a∈xs, a≠e → w a=false) :
    parity w xs=true := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · rw [parity,v,zero (fun a ha => only _ (List.mem_cons_of_mem _ ha)
        (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ ha)))]
      rfl
    · have ne : x≠e := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ h)
      rw [parity,only x (by simp) ne,ih (List.nodup_cons.mp nd).2 h
        (fun a ha na => only _ (List.mem_cons_of_mem _ ha) na)]
      rfl

theorem another_mark {E : Type*} [DecidableEq E] (w : E → Bool) (xs : List E) (nd : xs.Nodup)
    (even : parity w xs=false) (e : E) (he : e∈xs) (hit : w e=true) :
    ∃ a∈xs, a≠e ∧ w a=true := by
  by_contra! no
  exact Bool.noConfusion ((single w nd he hit (fun a ha ne => by simpa using no a ha ne)).symm.trans even)

theorem parity_diff {E : Type*} (w z : E → Bool) (xs : List E) :
    parity (fun e => xor (w e) (z e)) xs = xor (parity w xs) (parity z xs) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [parity,ih]
    cases w e <;> cases z e <;> cases parity w xs <;> cases parity z xs <;> rfl

end MostLikelyDelaunay.GridDiskParity
