-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingOrder

namespace MostLikelyDelaunay.PlaneEmbeddingOrient

open PlaneEmbeddingXor PlaneEmbeddingTree PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput
  PlaneEmbeddingOrder GridForest

def localOrder (face : Port n → F) (v p l r : Fin n) :=
  turns face v p l r ∨ turns face v p r l

private theorem cycleOrder (face : Port n → F) (v p l r : Fin n) :
    localOrder face v p l r → localOrder face v l r p ∧ localOrder face v r p l := by
  simp only [localOrder,turns]; grind

def Free (face : Port n → F) (p : Fin n) : Branch (Fin n) (Port n) → Prop
  | .tip d => d.1=p
  | .node v l r => localOrder face v p (neighbour l) (neighbour r) ∧ Free face v l ∧ Free face v r

def possible (face : Port n → F) (P : Component n) :=
  Free face (neighbour P.2) P.1 ∧ Free face (neighbour P.1) P.2

private theorem rotate (face : Port n → F) (v : Fin n) (l r b : Branch (Fin n) (Port n))
    (h : possible face (.node v l r,b)) :
    possible face (l,.node v r b) ∧ possible face (r,.node v b l) := by
  obtain ⟨⟨ord,fl,fr⟩,fb⟩ := h
  obtain ⟨left,right⟩ := cycleOrder face _ _ _ _ ord
  exact ⟨⟨fl,left,fr,fb⟩,⟨fr,right,fb,fl⟩⟩

private theorem reroot_preserves (face : Port n → F) (d : Port n) (b back out : Branch (Fin n) (Port n))
    (h : reroot d b back=some out) (p : possible face (b,back)) : possible face (.tip d,out) := by
  induction b generalizing back out with
  | tip a =>
    unfold reroot at h
    split at h
    · subst_vars; cases Option.some.inj h; exact p
    · contradiction
  | node v l r hl hr =>
    simp only [reroot] at h
    cases eq : reroot d l (.node v r back) with
    | some a =>
      rw [eq] at h; rw [Option.some.inj h] at eq
      exact hl _ _ eq (rotate _ _ _ _ _ p).1
    | none =>
      rw [eq] at h
      exact hr _ _ h (rotate _ _ _ _ _ p).2

private theorem cut_preserves (face : Port n → F) (d : Port n) (P : Component n)
    (out : Branch (Fin n) (Port n)) (h : cut d P=some out) (p : possible face P) : possible face (.tip d,out) := by
  unfold cut at h
  cases eq : reroot d P.1 P.2 with
  | some a =>
    rw [eq] at h; rw [Option.some.inj h] at eq
    exact reroot_preserves _ _ _ _ _ eq p
  | none =>
    rw [eq] at h
    exact reroot_preserves _ _ _ _ _ h ⟨p.2,p.1⟩

private theorem glue (face : Port n → F) (e : Port n) (P Q S : Component n)
    (p : possible face P) (q : possible face Q) (h : join e e.swap P Q=some S) : possible face S := by
  unfold join at h
  cases l : cut e P with
  | none => simp [l] at h
  | some x =>
    cases r : cut e.swap Q with
    | none => simp [l,r] at h
    | some y =>
      have eq : (x,y)=S := Option.some.inj (by simpa [l,r] using h)
      subst S
      obtain ⟨a,k⟩ := cut_preserves _ _ _ _ l p
      obtain ⟨b,j⟩ := cut_preserves _ _ _ _ r q
      change e.1=neighbour x at a
      change e.2=neighbour y at b
      exact ⟨b ▸ k,a ▸ j⟩

def FaceOrder (face : Port n → F) (es : Edges (Fin n)) := ∀ v a b c,
  atVertex es v=[a,b,c] → localOrder face v a.2 b.2 c.2

private theorem stars {es : Edges (Fin n)} (degree : ∀ v,(atVertex es v).length=3) (face : Port n → F)
    (rot : FaceOrder face es) (v : Fin n) : possible face (seed es v) := by
  have heads : ∀ p∈atVertex es v,p.1=v := by intro p h; simpa using (List.mem_filter.mp h).2
  specialize rot v
  generalize eq : atVertex es v=l at heads rot
  have deg : l.length=3 := eq ▸ degree v
  cases l with
  | nil => simp at deg
  | cons a l =>
    cases l with
    | nil => simp at deg
    | cons b l =>
      cases l with
      | nil => simp at deg
      | cons c l =>
        have nil : l=[] := List.length_eq_zero_iff.mp (by simpa using deg)
        subst l
        simp [seed,eq,PlaneEmbeddingSplice.star,possible,Free,neighbour]
        exact ⟨heads _ (by simp),rot _ _ _ rfl,heads _ (by simp),heads _ (by simp)⟩

theorem inherited (es tree : Edges (Fin n)) (degree : ∀ v,(atVertex es v).length=3) (face : Port n → F)
    (rot : FaceOrder face es) (v : Fin n) (P : Component n) (h : (build (seed es) tree)[v]=some P) :
    possible face P := by
  induction tree generalizing v P with
  | nil =>
    simp [build] at h
    subst P; exact stars degree face rot v
  | cons e rest ih =>
    by_cases take : key rest v=key rest e.1 ∨ key rest v=key rest e.2
    · simp [build,take] at h
      cases a : (build (seed es) rest)[e.1.val] with
      | none => simp [a] at h
      | some L =>
        cases b : (build (seed es) rest)[e.2.val] with
        | none => simp [a,b] at h
        | some R =>
          exact glue _ _ _ _ _ (ih e.1 L a) (ih e.2 R b) (by simpa [a,b] using h)
    · simp [build,take] at h
      exact ih _ _ h

end MostLikelyDelaunay.PlaneEmbeddingOrient
