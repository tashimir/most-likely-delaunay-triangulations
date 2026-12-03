-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridComponentSeparation

namespace MostLikelyDelaunay.GridComponentSeparation
open GridEdgeListProducer PlaneLayoutGrid
abbrev PointRow := ℕ × Coord
structure Segment where
  id : ℕ
  a : PointRow
  b : PointRow

def move (k : ℕ) (p : PointRow) : PointRow := (p.1,shift k p.2)
def shiftSeg (k : ℕ) (e : Segment) : Segment := ⟨e.id,move k e.a,move k e.b⟩
def atX (e : Segment) (s : ℚ) := mix e.a.2.1 e.b.2.1 s
def atY (e : Segment) (s : ℚ) := mix e.a.2.2 e.b.2.2 s

def Supported (c : Table) (es : List Segment) := ∀ e∈es,e.a∈c ∧ e.b∈c
def Planar (es : List Segment) := ∀ e∈es,∀ f∈es,e.id≠f.id → ∀ s t : ℚ,0≤s ∧ s≤1 → 0≤t ∧ t≤1 →
  atX e s=atX f t → atY e s=atY f t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)

def segments : List (Table × List Segment) → ℕ → List Segment
  | [],_ => []
  | (c,es)::rest,k => es.map (shiftSeg k) ++ segments rest (k+span c)

theorem shifted_X (e : Segment) (k : ℕ) (s : ℚ) : atX (shiftSeg k e) s=atX e s+k :=
  (translated e.a.2 e.b.2 k s).1

theorem shifted_Y (e : Segment) (k : ℕ) (s : ℚ) : atY (shiftSeg k e) s=atY e s := rfl

theorem assemble (blocks : List (Table × List Segment)) (k : ℕ)
    (good : ∀ t∈blocks,Supported t.1 t.2 ∧ Planar t.2) :
    Supported (combine (blocks.map Prod.fst) k) (segments blocks k) ∧ Planar (segments blocks k) := by
  induction blocks generalizing k with
  | nil =>
    constructor
    · intro e h; cases h
    · intro e h; cases h
  | cons head rest ih =>
    obtain ⟨c,es⟩ := head
    obtain ⟨near,plane⟩ := good _ List.mem_cons_self
    obtain ⟨far,tail⟩ := ih (k+span c) (fun t h => good t (.tail _ h))
    let cs := rest.map Prod.fst
    let later := segments rest (k+span c)
    have apart {e f : Segment} (he : e∈es) (hf : f∈later) (s t : ℚ)
        (hs : 0≤s ∧ s≤1) (ht : 0≤t ∧ t≤1) : atX (shiftSeg k e) s<atX f t :=
      disjoint_slabs c cs k e.a e.b f.a f.b (near _ he).1 (near _ he).2 (far _ hf).1 (far _ hf).2 s t hs ht
    constructor
    · intro e h
      change e∈es.map (shiftSeg k)++later at h
      change _∈combine (c::cs) k ∧ _∈combine (c::cs) k
      rw [combine_start]
      rcases List.mem_append.mp h with l|r
      · obtain ⟨p,mem,rfl⟩ := List.mem_map.mp l
        exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨p.a,(near _ mem).1,rfl⟩),
          List.mem_append_left _ (List.mem_map.mpr ⟨p.b,(near _ mem).2,rfl⟩)⟩
      · exact ⟨List.mem_append_right _ (far _ r).1,List.mem_append_right _ (far _ r).2⟩
    · intro e he f hf ne s t hs ht x y
      change e∈es.map (shiftSeg k)++later at he
      change f∈es.map (shiftSeg k)++later at hf
      rcases List.mem_append.mp he with l|r <;> rcases List.mem_append.mp hf with l'|r'
      · obtain ⟨ep,ee,rfl⟩ := List.mem_map.mp l
        obtain ⟨fp,fe,rfl⟩ := List.mem_map.mp l'
        rw [shifted_X,shifted_X] at x
        exact plane _ ee _ fe ne s t hs ht (by linarith) y
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp l
        exact ((apart hp r' s t hs ht).ne x).elim
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp l'
        exact ((apart hp r t s ht hs).ne x.symm).elim
      · exact tail _ r _ r' ne s t hs ht x y
end MostLikelyDelaunay.GridComponentSeparation
