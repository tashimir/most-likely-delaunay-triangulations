-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingForest
import MostLikelyDelaunay.PlaneEmbeddingChords

namespace MostLikelyDelaunay.PlaneEmbeddingInput

open PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingTree PlaneEmbeddingChords GridForest

def shape : Branch (Fin n) D → PlaneEmbeddingTree.Tree (n+1)
  | .tip _ => .leaf
  | .node v l r => .fork v.castSucc (shape l) (shape r)

def name : (p : Branch (Fin n) D) → Leaf (shape p) → D
  | .tip d,_ => d
  | .node _ l _,.inl i => name l i
  | .node _ _ r,.inr j => name r j

def locate [DecidableEq D] (d : D) : (p : Branch (Fin n) D) → Option (Leaf (shape p))
  | .tip a => if d=a then some () else none
  | .node _ l r => match locate d l with
    | some i => some (.inl i)
    | none => (locate d r).map Sum.inr

theorem locate_exact [DecidableEq D] (d : D) (p : Branch (Fin n) D) :
    (∀ i, locate d p=some i → name p i=d) ∧
    (d∈ports p → ∃ i, locate d p=some i) := by
  induction p with
  | tip a =>
    by_cases h : d=a <;> simp [locate,ports,name,h,eq_comm]
    exact ⟨(),rfl⟩
  | node v l r ihl ihr =>
    cases eq : locate d l with
    | some a =>
      refine ⟨?_,fun _ => ⟨.inl a,by simp [locate,eq]⟩⟩
      intro i hi
      simp [locate,eq] at hi
      rw [←Option.some.inj hi]
      exact ihl.1 _ eq
    | none =>
      have no : d∉ports l := by
        intro h; obtain ⟨i,hi⟩:=ihl.2 h; rw [eq] at hi; contradiction
      constructor
      · intro i hi
        cases z : locate d r with
        | none => simp [locate,eq,z] at hi; cases hi
        | some a =>
          simp [locate,eq,z] at hi
          rw [←Option.some.inj hi]
          exact ihr.1 _ z
      · intro h
        obtain ⟨a,ha⟩:=ihr.2 ((Multiset.mem_add.mp h).resolve_left no)
        exact ⟨.inr a,by simp [locate,eq,ha]; rfl⟩

def rooted (P : Component n) : PlaneEmbeddingTree.Tree (n+1) :=
  .fork (Fin.last n) (shape P.1) (shape P.2)

def portName (P : Component n) : Leaf (rooted P) → Port n
  | .inl i => name P.1 i
  | .inr i => name P.2 i

def point (P : Component n) (d : Port n) : Option (Leaf (rooted P)) :=
  match locate d P.1 with
  | some a => some (.inl a)
  | none => (locate d P.2).map Sum.inr

theorem point_exact (P : Component n) (d : Port n) :
    (∀ i, point P d=some i → portName P i=d) ∧
    (d∈tips P → ∃ i,point P d=some i) := by
  have left := locate_exact d P.1
  have right := locate_exact d P.2
  cases eq : locate d P.1 with
  | some a =>
    refine ⟨?_,fun _ => ⟨.inl a,by simp [point,eq]⟩⟩
    intro i h; simp [point,eq] at h; rw [←Option.some.inj h]; exact left.1 _ eq
  | none =>
    have no : d∉ports P.1 := by
      intro h; obtain ⟨a,ha⟩:=left.2 h; rw [eq] at ha; contradiction
    constructor
    · intro i hi
      cases z : locate d P.2 with
      | none => simp [point,eq,z] at hi; cases hi
      | some a =>
        simp [point,eq,z] at hi
        rw [←Option.some.inj hi]; exact right.1 _ z
    · intro h
      obtain ⟨a,ha⟩ := right.2 ((Multiset.mem_add.mp h).resolve_left no)
      exact ⟨.inr a,by simp [point,eq,ha]; rfl⟩

def chord (P : Component n) (e : Port n) : Option (Chord (rooted P)) := do
  let a ← point P e
  let b ← point P e.swap
  return (a,b)

theorem chord_defined (P : Component n) (e : Port n) (a : e∈tips P) (b : e.swap∈tips P) :
    ∃ c,chord P e=some c := by
  obtain ⟨i,hi⟩ := (point_exact P e).2 a
  obtain ⟨j,hj⟩ := (point_exact P e.swap).2 b
  exact ⟨(i,j),by simp [chord,hi,hj]⟩

theorem chord_names (P : Component n) (e : Port n) (c : Chord (rooted P)) (h : chord P e=some c) :
    portName P c.1=e ∧ portName P c.2=e.swap := by
  cases a : point P e with
  | none => simp [chord,a] at h
  | some i =>
    cases b : point P e.swap with
    | none => simp [chord,a,b] at h
    | some j =>
      simp [chord,a,b] at h
      subst c
      exact ⟨(point_exact P _).1 _ a,(point_exact P _).1 _ b⟩

def blocks (es : Edges (Fin n)) := build (seed es) (splitEdges es).tree

def chordList (es : Edges (Fin n)) (v : Fin n) :=
  (splitEdges es).chords.filter (fun e => key (splitEdges es).tree v == key (splitEdges es).tree e.1)

private theorem cut_fresh (es : Edges (Fin n)) (simple : (darts es).Nodup) (e : Port n)
    (he : e∈(splitEdges es).chords) : fresh (splitEdges es).tree e ∧ fresh (splitEdges es).tree e.swap := by
  obtain ⟨unique,_,disjoint⟩ := List.nodup_append.mp simple
  have perm := partition es
  obtain ⟨_,_,apart⟩ := List.nodup_append.mp (perm.nodup_iff.mpr unique)
  have inEs : e∈es := perm.mem_iff.mp (List.mem_append_right _ he)
  have a : e∉(splitEdges es).tree := fun h => apart _ h _ he rfl
  have b : e.swap∉(splitEdges es).tree := by
    intro h
    have hs : e.swap∈es := perm.mem_iff.mp (List.mem_append_left _ h)
    exact disjoint _ hs _ (List.mem_map.mpr ⟨e,inEs,rfl⟩) rfl
  exact ⟨⟨a,b⟩,⟨b,by simpa using a⟩⟩

theorem from_edges (es : Edges (Fin n)) (v : Fin n) (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) :
    ∃ P,(blocks es)[v]=some P ∧ ∀ e∈chordList es v, ∃ c,chord P e=some c := by
  let T := (splitEdges es).tree
  have sub : ∀ e∈T,e∈es := fun e h => (partition es).mem_iff.mp (List.mem_append_left _ h)
  obtain ⟨P,hP,leaves⟩:=assemble es T degree sub (correct es).1 v
  refine ⟨P,hP,?_⟩
  intro e inside
  obtain ⟨ch,hv⟩:=List.mem_filter.mp inside
  have hclass : key T v = key T e.1 := by simpa using hv
  have input : e∈es := (partition es).mem_iff.mp (List.mem_append_right _ ch)
  have conn : Reach T e.1 e.2 := (spanning es ..).mpr (.rel _ _ input)
  have eq : key T e.1 = key T e.2 := ((correct T).2.2 ..).mpr conn
  have freshE := cut_fresh es simple e ch
  apply chord_defined
  · exact (leaves e freshE.1).mpr ⟨List.mem_append_left _ input,hclass⟩
  · exact (leaves e.swap freshE.2).mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨e,input,rfl⟩),hclass.trans eq⟩

def terminalPairs (P : Component n) (es : Edges (Fin n)) (v : Fin n) :=
  (chordList es v).filterMap (chord P)

private theorem distinct_chords (P : Component n) (es : Edges (Fin n)) (simple : (darts es).Nodup)
    (l : Edges (Fin n)) (unique : l.Nodup) (sub : ∀ e∈l,e∈es) :
    (l.filterMap (chord P)).Pairwise separate := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have ne := (List.nodup_cons.mp unique).1
    have tail := ih (List.nodup_cons.mp unique).2 (fun f h => sub f (.tail _ h))
    have eIn := sub e (List.mem_cons_self ..)
    cases h : chord P e with
    | none => simpa [h] using tail
    | some i =>
      simp only [List.filterMap_cons,h,List.pairwise_cons]
      refine ⟨?_,tail⟩
      intro j hj
      obtain ⟨f,hf,hj⟩ := List.mem_filterMap.mp hj
      obtain ⟨ia,ib⟩ := chord_names _ _ _ h
      obtain ⟨ja,jb⟩ := chord_names _ _ _ hj
      have ef : e≠f := fun eq => ne (eq ▸ hf)
      have rev : e≠f.swap := fun eq => (List.nodup_append.mp simple).2.2 _ eIn _
        (List.mem_map.mpr ⟨f,sub f (.tail _ hf),rfl⟩) eq
      have rev' : e.swap≠f := fun eq => rev (by simpa using congrArg Prod.swap eq)
      have both : e.swap≠f.swap := fun eq => ef (by simpa using congrArg Prod.swap eq)
      exact ⟨fun eq => ef (ia.symm.trans ((congrArg (portName P) eq).trans ja)),
        fun eq => rev' (ib.symm.trans ((congrArg (portName P) eq).trans ja)),
        fun eq => rev (ia.symm.trans ((congrArg (portName P) eq).trans jb)),
        fun eq => both (ib.symm.trans ((congrArg (portName P) eq).trans jb))⟩

theorem derived_pairs_separate (P : Component n) (es : Edges (Fin n)) (v : Fin n)
    (simple : (darts es).Nodup) : (terminalPairs P es v).Pairwise separate := by
  apply distinct_chords P es simple
  · exact ((List.nodup_append.mp ((partition es).nodup_iff.mpr
      (List.nodup_append.mp simple).1)).2.1).filter _
  · intro e h
    exact (partition es).mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp h).1)

private theorem all_pairs_count (P : Component n) (l : Edges (Fin n))
    (h : ∀ e∈l,∃ c,chord P e=some c) : (l.filterMap (chord P)).length=l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨c,hc⟩ := h e (List.mem_cons_self ..)
    simp [hc,ih (fun f hf => h f (.tail _ hf))]

theorem compute_component (es : Edges (Fin n)) (v : Fin n) (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) :
    ∃ P,(blocks es)[v]=some P ∧ (terminalPairs P es v).length=(chordList es v).length ∧
      let t := rooted P
      let cs := terminalPairs P es v
      (∃ x, cs.Pairwise (fun a b => alternates t x a b=false)) →
        cs.Pairwise (fun a b => alternates t (PlaneEmbeddingXor.solve _ (matrix t cs)).val a b=false) := by
  obtain ⟨P,hp,cover⟩ := from_edges es v degree simple
  exact ⟨P,hp,all_pairs_count P _ cover,
    compute_rotations _ _ (derived_pairs_separate P es v simple)⟩

end MostLikelyDelaunay.PlaneEmbeddingInput
