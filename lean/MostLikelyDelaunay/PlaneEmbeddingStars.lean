-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingOrient

namespace MostLikelyDelaunay.PlaneEmbeddingStars

open PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingOrder GridForest

def incident (es : Edges (Fin n)) (v p a b : Fin n) :=
  (↑(atVertex es v) : Multiset (Port n))={(v,p)}+{(v,a)}+{(v,b)}

private theorem cyclic (es : Edges (Fin n)) (v p a b : Fin n) (h : incident es v p a b) :
    incident es v a b p ∧ incident es v b p a := by
  unfold incident at *
  rw [h]
  constructor <;> ac_rfl

def Free (es : Edges (Fin n)) (p : Fin n) : Branch (Fin n) (Port n) → Prop
  | .tip d => d.1=p
  | .node v l r => incident es v p (neighbour l) (neighbour r) ∧ Free es v l ∧ Free es v r

def possible (es : Edges (Fin n)) (P : Component n) :=
  Free es (neighbour P.2) P.1 ∧ Free es (neighbour P.1) P.2

private theorem rotate (es : Edges (Fin n)) (v : Fin n) (l r b : Branch (Fin n) (Port n))
    (h : possible es (.node v l r,b)) :
    possible es (l,.node v r b) ∧ possible es (r,.node v b l) := by
  obtain ⟨⟨ord,fl,fr⟩,fb⟩ := h
  obtain ⟨left,right⟩ := cyclic es _ _ _ _ ord
  exact ⟨⟨fl,left,fr,fb⟩,⟨fr,right,fb,fl⟩⟩

private theorem reroot_preserves (es : Edges (Fin n)) (d : Port n) (b back out : Branch (Fin n) (Port n))
    (h : reroot d b back=some out) (p : possible es (b,back)) : possible es (.tip d,out) := by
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

private theorem cut_preserves (es : Edges (Fin n)) (d : Port n) (P : Component n)
    (out : Branch (Fin n) (Port n)) (h : cut d P=some out) (p : possible es P) : possible es (.tip d,out) := by
  unfold cut at h
  cases eq : reroot d P.1 P.2 with
  | some a =>
    rw [eq] at h; rw [Option.some.inj h] at eq
    exact reroot_preserves _ _ _ _ _ eq p
  | none =>
    rw [eq] at h
    exact reroot_preserves _ _ _ _ _ h ⟨p.2,p.1⟩

private theorem glue (es : Edges (Fin n)) (e : Port n) (P Q S : Component n)
    (p : possible es P) (q : possible es Q) (h : join e e.swap P Q=some S) : possible es S := by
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

private theorem stars {es : Edges (Fin n)} (degree : ∀ v,(atVertex es v).length=3)
    (v : Fin n) : possible es (seed es v) := by
  have heads : ∀ p∈atVertex es v,p.1=v := by intro p h; simpa using (List.mem_filter.mp h).2

  generalize eq : atVertex es v=l at heads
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
        exact ⟨heads _ (by simp),by unfold incident;rw [eq]; have ha:=heads a (by simp); have hb:=heads b (by simp); have hc:=heads c (by simp); cases a;cases b;cases c;simp_all; rfl,heads _ (by simp),heads _ (by simp)⟩

theorem inherited (es tree : Edges (Fin n)) (degree : ∀ v,(atVertex es v).length=3)
    (v : Fin n) (P : Component n) (h : (build (seed es) tree)[v]=some P) :
    possible es P := by
  induction tree generalizing v P with
  | nil =>
    simp [build] at h
    subst P; exact stars degree v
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

end MostLikelyDelaunay.PlaneEmbeddingStars
