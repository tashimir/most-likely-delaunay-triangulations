-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputComputedFaces
import MostLikelyDelaunay.BitGridInputFirstReturn

namespace MostLikelyDelaunay.BitGridInputOrbitTransfer

open GridForest GridFaceContraction BitGridInputFirstReturn BitGridInputFaceReach
  PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingPorts PlaneEmbeddingIndex PlaneEmbeddingTree
  PlaneEmbeddingChords PlaneEmbeddingXor PlaneEmbeddingOrder PlaneEmbeddingSplice BitGridInputEmbedding
  BitGridInputComputedFaces

variable {n : ℕ}

abbrev Dart (es : Edges (Fin n)) (v : Fin n) := {d : Port n // d∈darts es ∧ key es d.1=key es v}

private theorem keys (es : Edges (Fin n)) (a b : Fin n) :
    key (splitEdges es).tree a=key (splitEdges es).tree b ↔ key es a=key es b :=
  ((correct _).2.2 a b).trans ((spanning es a b).trans ((correct es).2.2 a b).symm)

private theorem has (es : Edges (Fin n)) (v : Fin n) (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) {P : Component n} (hp : (blocks es)[v]=some P) (r : Row (n+1))
    (d : Port n) : d∈perimeter r P ↔ ∃ e∈chordList es v, d=e ∨ d=e.swap := by
  refine ⟨(all_chords degree simple hp _ (perimeter_tips r P)).2 _,?_⟩
  rintro ⟨e,he,alt⟩
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp he
  let j : Fin (chordList es v).length := ⟨i,hi⟩
  have l : label es v j=e := eq
  have pair := (index_data es v P r degree simple hp).1 j
  rw [l] at pair
  rcases alt with rfl|rfl
  · exact List.mem_of_getElem? pair.1
  · exact List.mem_of_getElem? pair.2.1

theorem side {es : Edges (Fin n)} {v : Fin n} (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) {P : Component n} (hp : (blocks es)[v]=some P)
    (r : Row (n+1)) {d} (h : d∈perimeter r P) : d∈darts es ∧ key es d.1=key es v := by
  obtain ⟨e,he,alt⟩ := (has es v degree simple hp r _).1 h
  obtain ⟨keep,component⟩ := List.mem_filter.mp he
  have original : e∈es := (partition es).mem_iff.mp (List.mem_append_right _ keep)
  have here : key es v=key es e.1 := (keys es _ _).1 (by simpa using component)
  have dIn := (dart_mem es e).2 (.inl original)
  rcases alt with rfl|rfl
  · exact ⟨dIn,here.symm⟩
  · exact ⟨(dart_mem es _).2 (.inr original),((dart_key es e dIn).symm.trans here.symm)⟩

def name {es : Edges (Fin n)} {v : Fin n} (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) {P : Component n} (hp : (blocks es)[v]=some P)
    (r : Row (n+1)) (i : Fin (perimeter r P).length) : Dart es v :=
  ⟨(perimeter r P)[i.val],side degree simple hp r (List.getElem_mem i.isLt)⟩

def read {es : Edges (Fin n)} {v : Fin n} (ds : List (Port n)) (d : Dart es v) : Option (Fin ds.length) :=
  let idx := ds.idxOf d.val
  if h : idx<ds.length then some ⟨idx,h⟩ else none

theorem identifies {es : Edges (Fin n)} {v : Fin n} (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) {P : Component n} (hp : (blocks es)[v]=some P)
    (r : Row (n+1)) (d : Dart es v) (t : Fin (perimeter r P).length) :
    read (perimeter r P) d=some t ↔ d=name degree simple hp r t := by
  let ds := perimeter r P
  have nd : ds.Nodup := (all_chords degree simple hp _ (perimeter_tips r P)).1
  constructor
  · intro h
    dsimp only [read] at h
    split at h
    next valid =>
      have eq := congrArg Fin.val (Option.some.inj h)
      apply Subtype.ext
      change d.val=ds[t.val]
      have ix : ds.idxOf d.val < ds.length := valid
      have orig : ds[ds.idxOf d.val]=d.val := ds.getElem_idxOf ix
      simpa only [←eq] using orig.symm
    next => contradiction
  · intro h
    subst d
    have ix := nd.idxOf_getElem t.val t.isLt
    change (if h : ds.idxOf ds[t.val] < ds.length then some ⟨ds.idxOf ds[t.val],h⟩ else none)=some t
    split
    next h => exact congrArg some (Fin.ext ix)
    next h => exact False.elim (h (by rw [ix]; exact t.isLt))

theorem reaches {es : Edges (Fin n)} {v : Fin n} (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) {P : Component n} (hp : (blocks es)[v]=some P)
    (r : Row (n+1)) (p : Dart es v → Dart es v) (head : ∀ d,(p d).val.1=d.val.2)
    (back : ∀ d,(p d).val.2≠d.val.1) (d : Dart es v) :
    ∃ i<n, ∃ t, read (perimeter r P) ((p^[i]) d)=some t := by
  let path (k : ℕ) := (p^[k]) d
  let pt (k : ℕ) := (path k).val.1
  have nxt (k : ℕ) : path (k+1)=p (path k) := Function.iterate_succ_apply' ..
  have same (k : ℕ) : pt (k+1)=(path k).val.2 := by simpa only [pt,nxt] using head (path k)
  have turn (k : ℕ) : s(pt k,pt (k+1)) ≠ s(pt (k+1),pt (k+2)) := by
    intro h
    have jump : pt (k+2) ≠ pt k := by
      rw [same (k+1),nxt]; exact back (path k)
    have eq := Sym2.eq_iff.mp h; exact jump (by grind)
  obtain ⟨i,cap,out⟩ := leaves_forest _ (spanning_forest es).1 pt turn
  let q := path i
  have off : ¬(graph (splitEdges es).tree).Adj q.val.1 q.val.2 := by simpa only [same,pt] using out
  have u : q.val.1≠q.val.2 := by
    have mem := (dart_mem es q.val).1 q.property.1
    obtain ⟨⟨a,b⟩,_⟩ := q
    intro e; change a=b at e; subst b
    exact (List.nodup_append.mp simple).2.2 (a,a) (by simpa using mem) (a,a)
      (List.mem_map.mpr ⟨(a,a),by simpa using mem,rfl⟩) rfl
  have connected := (keys es _ _).2 q.property.2.symm
  have other := (keys es _ _).2 (dart_key es q.val q.property.1)
  have inside : q.val∈perimeter r P := by
    apply (has es v degree simple hp r _).2
    rcases (dart_mem es q.val).1 q.property.1 with h|h
    · have cut := (List.mem_append.mp ((partition es).mem_iff.mpr h)).resolve_left (fun tr => off (adj_mem.mpr ⟨u,.inl tr⟩))
      exact ⟨_,List.mem_filter.mpr ⟨cut,by simpa using connected⟩,.inl rfl⟩
    · have cut := (List.mem_append.mp ((partition es).mem_iff.mpr h)).resolve_left (fun tr => off (adj_mem.mpr ⟨u,.inr tr⟩))
      exact ⟨_,List.mem_filter.mpr ⟨cut,by simpa using connected.trans other⟩,.inr rfl⟩
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp inside
  refine ⟨i,by simpa using cap,⟨k,hk⟩,(identifies degree simple hp r _ _).2 ?_⟩
  exact Subtype.ext eq.symm

noncomputable def correspondence {es : Edges (Fin n)} {v : Fin n} (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) {P : Component n} (hp : (blocks es)[v]=some P)
    (r : Row (n+1)) (p : Dart es v → Dart es v) (head : ∀ d,(p d).val.1=d.val.2)
    (back : ∀ d,(p d).val.2≠d.val.1)
    (follows : ∀ t, First p (read (perimeter r P)) ((pairing (rawSlots es v P r degree simple hp)).facePerm t)
      (p (name degree simple hp r t))) :
    Classes p ≃ (pairing (rawSlots es v P r degree simple hp)).Faces :=
  originalFaces _ p
    ⟨read _, name degree simple hp r, identifies degree simple hp r,fun d => by
      obtain ⟨i,_,t,eq⟩ := reaches degree simple hp r p head back d
      exact ⟨i,t,eq⟩,follows⟩

end MostLikelyDelaunay.BitGridInputOrbitTransfer
