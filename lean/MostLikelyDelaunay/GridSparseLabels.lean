-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRawBounds

namespace MostLikelyDelaunay.GridSparseLabels
open GridEdgeListProducer PlaneEmbeddingForest PlaneLayoutGrid

def names (raw : List Arc) := (raw.flatMap (fun p => [p.1,p.2])).dedup

theorem names_exact (raw : List Arc) (v : ℕ) : v∈names raw ↔ ∃ e∈raw,v=e.1 ∨ v=e.2 := by
  simp [names,List.mem_flatMap]

def index (raw : List Arc) (v : ℕ) (h : v∈names raw) : Fin (names raw).length :=
  ⟨(names raw).idxOf v,List.idxOf_lt_length_of_mem h⟩

def ends (raw : List Arc) (e : {e // e∈raw}) : Port (names raw).length :=
  (index raw e.val.1 ((names_exact ..).2 ⟨_,e.property,.inl rfl⟩),
   index raw e.val.2 ((names_exact ..).2 ⟨_,e.property,.inr rfl⟩))

def encoded (raw : List Arc) := raw.attach.map (ends raw)
def decode (raw : List Arc) (e : Port (names raw).length) : Arc :=
  ((names raw).get e.1,(names raw).get e.2)

theorem reads (raw : List Arc) (v : ℕ) (h : v∈names raw) : (names raw).get (index raw v h)=v :=
  (names raw).getElem_idxOf (List.idxOf_lt_length_of_mem h)

theorem restores (raw : List Arc) : (encoded raw).map (decode raw)=raw := by
  have eq (e : {e // e∈raw}) : decode raw (ends raw e)=e.val := Prod.ext
    (reads _ _ ((names_exact ..).2 ⟨_,e.property,.inl rfl⟩))
    (reads _ _ ((names_exact ..).2 ⟨_,e.property,.inr rfl⟩))
  simp only [encoded,List.map_map,Function.comp_def,eq]
  exact List.unattach_attach

theorem compact (raw : List Arc) : (names raw).Nodup ∧ (names raw).length≤2*raw.length := by
  refine ⟨List.nodup_dedup _,?_⟩
  have h := (List.dedup_sublist (l:=raw.flatMap (fun p => [p.1,p.2]))).length_le
  simpa [names,List.length_flatMap,Nat.mul_comm] using h

def fromLabelledEdges (raw : List Arc) : Option (List (ℕ × Coord)) := do
  let out ← compute (encoded raw)
  return List.ofFn fun i : Fin (names raw).length => ((names raw).get i,out.grid.x i,out.grid.y i)

theorem certified {raw : List Arc} {table : List (ℕ × Coord)} (h : fromLabelledEdges raw=some table) :
    ∃ P : GridInput (names raw).length (encoded raw).length,
      P.g=(encoded raw).get ∧ (encoded raw).map (decode raw)=raw ∧ meetsOnlyAtEnds P ∧
      table=List.ofFn (fun i => ((names raw).get i,P.x i,P.y i)) ∧
      ∀ i,P.x i<2^(30*raw.length+4) ∧ P.y i<2^(30*raw.length+4) := by
  unfold fromLabelledEdges at h
  cases ok : compute (encoded raw) with
  | none => simp [ok] at h
  | some out =>
    simp [ok] at h
    refine ⟨out.grid,out.labels,restores raw,out.planar,h.symm,?_⟩
    have n := (compact raw).2
    have pw := Nat.pow_le_pow_right (by decide : 0<2)
      (show 15*(names raw).length+4≤30*raw.length+4 by omega)
    intro i
    obtain ⟨x,y⟩ := compute_width _ _ ok i
    exact ⟨x.trans_le pw,y.trans_le pw⟩

end MostLikelyDelaunay.GridSparseLabels
