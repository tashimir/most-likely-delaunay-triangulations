-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridComponentSeparation
import MostLikelyDelaunay.GridDiskComponentDrawing

namespace MostLikelyDelaunay.GridDiskPacked
open GridEdgeListProducer GridComponentSeparation PlaneLayoutGrid
def offset : List Table → ℕ → ℕ
  | _,0 => 0
  | [],_+1 => 0
  | c::cs,i+1 => span c+offset cs i

theorem offsets (cs : List Table) (i j : Fin cs.length) (ord : i<j) :
    offset cs i + span (cs.get i) ≤ offset cs j := by
  induction cs with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ ord).elim
      | succ j => simp [offset]
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ ord).elim
      | succ j =>
        have h := ih i j (by simpa using ord)
        simp [offset] at *; omega

theorem occurrences (cs : List Table) (start k : ℕ) (p : Coord) :
    (k,p)∈combine cs start ↔ ∃ (i : Fin cs.length) (q : Coord),(k,q)∈cs.get i ∧
      p=shift (start+offset cs i) q := by
  induction cs generalizing start with
  | nil => simp [combine]
  | cons c cs ih =>
    rw [combine_start,List.mem_append,ih]
    constructor
    · rintro (hd|⟨i,q,h,eq⟩)
      · obtain ⟨⟨j,q⟩,h,eq⟩ := List.mem_map.mp hd
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨0,q,h,by simp [offset]⟩
      · exact ⟨i.succ,q,h,by simpa [offset,Nat.add_assoc] using eq⟩
    · rintro ⟨i,q,h,eq⟩
      cases i using Fin.cases with
      | zero =>
        refine Or.inl (List.mem_map.mpr ⟨(k,q),h,?_⟩)
        simp [offset] at eq; simp [eq]
      | succ i =>
        exact Or.inr ⟨i,q,h,by simpa [offset,Nat.add_assoc] using eq⟩

structure Pieces {n m : ℕ} (g : RoutingInput.Edges n m) (cs : List Table) where
  component : Fin n → Fin cs.length
  localPoint : Fin n → Coord
  rows : ∀ (v : Fin n) i p, (v.val,p)∈cs.get i ↔ component v=i ∧ p=localPoint v
  stays : ∀ e,component (g e).1=component (g e).2
  distinct : ∀ u v, component u=component v → localPoint u=localPoint v → u=v
  noLoop : ∀ e,(g e).1≠(g e).2
  planar : ∀ e f, e≠f → component (g e).1=component (g f).1 → ∀ s t : ℚ,
    0≤s → s≤1 → 0≤t → t≤1 →
    mix (localPoint (g e).1).1 (localPoint (g e).2).1 s =
      mix (localPoint (g f).1).1 (localPoint (g f).2).1 t →
    mix (localPoint (g e).1).2 (localPoint (g e).2).2 s =
      mix (localPoint (g f).1).2 (localPoint (g f).2).2 t →
    (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)

namespace Pieces
variable {g : RoutingInput.Edges n m} {cs : List Table}

def point (P : Pieces g cs) (v : Fin n) := shift (offset cs (P.component v)) (P.localPoint v)

theorem entry (P : Pieces g cs) (v : Fin n) (p : Coord) :
    (v.val,p)∈combine cs 0 ↔ p=P.point v := by
  rw [occurrences]
  constructor
  · rintro ⟨i,q,h,eq⟩; obtain ⟨rfl,rfl⟩ := (P.rows v i q).1 h
    simpa [point] using eq
  · rintro rfl
    exact ⟨P.component v,P.localPoint v,(P.rows ..).2 ⟨rfl,rfl⟩,by simp [point]⟩

theorem lookup (P : Pieces g cs) (v : Fin n) : (combine cs 0).lookup v.val=some (P.point v) := by
  have hit := (P.entry v _).2 rfl
  cases eq : (combine cs 0).lookup v.val with
  | none =>
    have h := List.lookup_eq_none_iff.mp eq _ hit
    simp at h
  | some q =>
    obtain ⟨l,r,h,_⟩ := List.lookup_eq_some_iff.mp eq
    have present : (v.val,q)∈combine cs 0 := by rw [h]; simp
    exact congrArg some ((P.entry v q).1 present)

end Pieces
end MostLikelyDelaunay.GridDiskPacked
