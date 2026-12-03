-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingPorts

namespace MostLikelyDelaunay.PlaneEmbeddingIndex

open PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingTree PlaneEmbeddingOrder
  PlaneEmbeddingPorts GridForest

def label (es : Edges (Fin n)) (v : Fin n) (i : Fin (chordList es v).length) : Port n := (chordList es v)[i.val]

theorem label_mem (es : Edges (Fin n)) (v : Fin n) (i : Fin (chordList es v).length) :
    label es v i∈es := (partition es).mem_iff.mp
      (List.mem_append_right _ (List.mem_filter.mp (List.getElem_mem i.isLt)).1)

private theorem tag_inj (es : Edges (Fin n)) (v : Fin n) (simple : (darts es).Nodup) :
    Function.Injective (label es v) := by
  have nd := (List.nodup_append.mp ((partition es).nodup_iff.mpr (List.nodup_append.mp simple).1)).2.1
  have sub : (chordList es v).Nodup := nd.filter _
  intro i j eq
  exact Fin.ext (sub.getElem_inj.mp eq)

private theorem no_swap (es : Edges (Fin n)) (v : Fin n) (simple : (darts es).Nodup)
    (i j : Fin (chordList es v).length) : label es v i≠(label es v j).swap := fun eq =>
  (List.nodup_append.mp simple).2.2 _ (label_mem es v i) _
    (List.mem_map.mpr ⟨label es v j,label_mem es v j,rfl⟩) eq

def positions (ds : List (Port n)) (d : Port n) : ℕ × ℕ := (ds.idxOf d,ds.idxOf d.swap)

private theorem index_eq (l : List (Port n)) (nd : l.Nodup) {i a} (atI : l[i]?=some a) : l.idxOf a=i := by
  obtain ⟨hi,h⟩ := List.getElem?_eq_some_iff.mp atI
  rw [←h]
  exact nd.idxOf_getElem i hi

theorem chord_positions {es : Edges (Fin n)} {v : Fin n} (P : Component n) (x : PlaneEmbeddingXor.Row (n+1))
    (degree : ∀ v,(atVertex es v).length=3) (simple : (darts es).Nodup)
    (hp : (blocks es)[v]=some P) {e c} (h : chord P e=some c) :
    positions (perimeter x P) e=(position x (rooted P) c.1, position x (rooted P) c.2) := by
  have unique := (all_chords degree simple hp _ (perimeter_tips x P)).1
  obtain ⟨l,r⟩:=chord_names _ _ _ h
  exact Prod.ext (index_eq _ unique (l ▸ at_position x P c.1)) (index_eq _ unique (r ▸ at_position x P c.2))

def occurs {n m : ℕ} (lab : Fin m → Port n) (d : Port n) (i : Fin m) := d=lab i ∨ d=(lab i).swap

theorem unique_labels (es : Edges (Fin n)) (v : Fin n) (P : Component n) (x : PlaneEmbeddingXor.Row (n+1))
    (degree : ∀ v,(atVertex es v).length=3) (simple : (darts es).Nodup) (hp : (blocks es)[v]=some P) :
    ∀ d∈perimeter x P,∃! i,occurs (label es v) d i := by
  intro d hd
  obtain ⟨e,he,alt⟩:=(all_chords degree simple hp _ (perimeter_tips x P)).2 d hd
  obtain ⟨i,hi,ie⟩:=List.mem_iff_getElem.mp he
  let k : Fin (chordList es v).length:=⟨i,hi⟩
  have K : label es v k=e := ie
  have own : occurs (label es v) d k := by unfold occurs; rw [K]; exact alt
  refine ⟨k,own,?_⟩
  intro j hj
  rcases hj with a|a <;> rcases own with b|b
  · exact tag_inj es v simple (a.symm.trans b)
  · exact False.elim ((no_swap es v simple j k) (a.symm.trans b))
  · exact False.elim ((no_swap es v simple k j) (b.symm.trans a))
  · exact tag_inj es v simple (by simpa using congrArg Prod.swap (a.symm.trans b))

theorem index_data (es : Edges (Fin n)) (v : Fin n) (P : Component n) (x : PlaneEmbeddingXor.Row (n+1))
    (degree : ∀ v,(atVertex es v).length=3) (simple : (darts es).Nodup) (hp : (blocks es)[v]=some P) :
    let ds := perimeter x P
    let lab := label es v
    (∀ i, ds[(positions ds (lab i)).1]?=some (lab i) ∧
       ds[(positions ds (lab i)).2]?=some (lab i).swap ∧ (positions ds (lab i)).1≠(positions ds (lab i)).2) ∧
    ∀ k, (hk : k<ds.length) → ∃! i,occurs lab ds[k] i := by
  obtain ⟨Q,hQ,all⟩:=from_edges es v degree simple
  have h : Q=P := Option.some.inj (hQ.symm.trans hp); subst Q
  constructor
  · intro i
    let e := label es v i
    obtain ⟨c,hc⟩ := all e (List.getElem_mem i.isLt)
    obtain ⟨a,b⟩ := chord_names _ _ _ hc
    rw [chord_positions P x degree simple hp hc]
    have l := at_position x P c.1
    have r := at_position x P c.2
    rw [a] at l
    rw [b] at r
    refine ⟨l,r,?_⟩
    intro eq
    change position x (rooted P) c.1=position x (rooted P) c.2 at eq
    rw [eq] at l
    exact (no_swap es v simple i i) (Option.some.inj (l.symm.trans r))
  · intro k hk
    exact unique_labels es v P x degree simple hp _ (List.getElem_mem hk)

end MostLikelyDelaunay.PlaneEmbeddingIndex
