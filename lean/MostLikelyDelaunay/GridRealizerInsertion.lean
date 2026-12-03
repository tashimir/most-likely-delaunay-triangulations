-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRealizerBits

namespace MostLikelyDelaunay.GridInsertion

variable {V : Type} [DecidableEq V]

def insertAfter (k v : ℕ) := if k<v then v+1 else v

theorem insert_strict {k a b : ℕ} (h : a<b) : insertAfter k a < insertAfter k b := by
  unfold insertAfter; split <;> split <;> omega

theorem insert_le {k a b : ℕ} (h : a≤b) : insertAfter k a ≤ insertAfter k b := by
  obtain rfl|h := h.eq_or_lt
  · rfl
  · exact (insert_strict h).le

def place (x : V → ℕ) (z anchor u : V) := if u=z then x anchor+1 else insertAfter (x anchor) (x u)

theorem old_lt (x : V → ℕ) {z anchor u v : V} (hu : u≠z) (hv : v≠z) (lt : x u<x v) :
    place x z anchor u < place x z anchor v := by
  simpa [place,hu,hv] using (insert_strict (k:=x anchor) lt)

theorem above (x : V → ℕ) {z anchor v : V} (old : v≠z) (h : x anchor < x v) :
    place x z anchor z < place x z anchor v := by
  simp [place,insertAfter,old,h]

theorem below (x : V → ℕ) {z anchor v : V} (old : v≠z) (h : x v≤x anchor) :
    place x z anchor v < place x z anchor z := by
  simp [place,insertAfter,old,not_lt.mpr h]; omega

def East (x y : V → ℕ) (u v : V) := x u < x v ∧ y v < y u

structure Frontier (x y : V → ℕ) (seen front : V → Prop) : Prop where
  inside : ∀ v, front v → seen v
  order : ∀ u v, front u → front v → u≠v → East x y u v ∨ East x y v u
  covers : ∀ v, seen v → ∃ u, front u ∧ (u=v ∨ (x u<x v ∧ y u<y v))

namespace Frontier

variable {x y : V → ℕ} {seen front : V → Prop} {l r z : V}

omit [DecidableEq V] in
private theorem ylt (F : Frontier x y seen front) {u v : V}
    (fu : front u) (fv : front v) (h : x u<x v) : y v<y u := by
  have ne : u≠v := by rintro rfl; omega
  rcases F.order u v fu fv ne with e|e
  · exact e.2
  · exact False.elim (lt_asymm h e.1)

omit [DecidableEq V] in
private theorem yle (F : Frontier x y seen front) {u v : V}
    (fu : front u) (fv : front v) (h : x u≤x v) : y v≤y u := by
  by_cases eq : u=v
  · subst v; rfl
  · rcases F.order u v fu fv eq with e|e
    · exact e.2.le
    · exact False.elim ((not_lt.mpr h) e.1)

omit [DecidableEq V] in
private theorem side (F : Frontier x y seen front) (right : front r) (lr : x l<x r)
    {f : V} (ff : front f) : x l<x f ∨ y r<y f := by
  by_cases lf : x l<x f
  · exact .inl lf
  · exact .inr (F.ylt ff right (lt_of_le_of_lt (not_lt.mp lf) lr))

theorem new_vertex (F : Frontier x y seen front) (right : front r) (lr : x l<x r)
    (fresh : ¬ seen z) {v : V} (sv : seen v) :
    place x z l z < place x z l v ∨ place y z r z < place y z r v := by
  obtain ⟨f,ff,hh⟩ := F.covers v sv
  have hx : x f≤x v := hh.elim (fun h => h ▸ le_rfl) (fun h => h.1.le)
  have hy : y f≤y v := hh.elim (fun h => h ▸ le_rfl) (fun h => h.2.le)
  have ne : v≠z := fun e => fresh (e ▸ sv)
  rcases F.side right lr ff with h | h
  · exact .inl (above x ne (h.trans_le hx))
  · exact .inr (above y ne (h.trans_le hy))

theorem new_edge (F : Frontier x y seen front) (right : front r) (lr : x l<x r)
    (fresh : ¬seen z) {u v : V} (fu : front u) (lower : x l≤x u) (upper : x u≤x r)
    (sv : seen v) (ne : v≠u) :
    (place x z l z<place x z l v ∧ place x z l u<place x z l v) ∨
    (place y z r z<place y z r v ∧ place y z r u<place y z r v) := by
  have vz : v≠z := fun e => fresh (e ▸ sv)
  have uz : u≠z := fun e => fresh (e ▸ F.inside u fu)
  obtain ⟨f,ff,old⟩ := F.covers v sv
  have hx : x f≤x v := old.elim (fun h => h ▸ le_rfl) (fun h => h.1.le)
  have hy : y f≤y v := old.elim (fun h => h ▸ le_rfl) (fun h => h.2.le)
  by_cases eq : f=u
  · subst f
    have dom := old.resolve_left ne.symm
    rcases F.side right lr fu with h|h
    · exact .inl ⟨above x vz (h.trans dom.1),old_lt x uz vz dom.1⟩
    · exact .inr ⟨above y vz (h.trans dom.2),old_lt y uz vz dom.2⟩
  · rcases F.order f u ff fu eq with before|after
    · have vl := before.2.trans_le hy
      exact .inr ⟨above y vz (lt_of_le_of_lt (F.yle fu right upper) vl),old_lt y uz vz vl⟩
    · have vl := after.1.trans_le hx
      exact .inl ⟨above x vz (lt_of_le_of_lt lower vl),old_lt x uz vz vl⟩

def remains (front : V → Prop) (x : V → ℕ) (l r u : V) := front u ∧ (x u≤x l ∨ x r≤x u)
def updateFront (front : V → Prop) (x : V → ℕ) (l r z u : V) := u=z ∨ remains front x l r u

theorem update (F : Frontier x y seen front) (right : front r)
    (lr : x l<x r) (fresh : ¬seen z) :
    Frontier (place x z l) (place y z r) (fun v => v=z ∨ seen v) (updateFront front x l r z) := by
  have distinct {u} (fu : front u) : u≠z := fun e => fresh (e ▸ F.inside u fu)
  have cmp {u} (h : remains front x l r u) :
      East (place x z l) (place y z r) u z ∨ East (place x z l) (place y z r) z u := by
    obtain ⟨fu,hu⟩ := h
    rcases hu with a|b
    · exact .inl ⟨below x (distinct fu) a,above y (distinct fu) (F.ylt fu right (lt_of_le_of_lt a lr))⟩
    · exact .inr ⟨above x (distinct fu) (lr.trans_le b),below y (distinct fu) (F.yle right fu b)⟩
  refine ⟨fun v h => ?_,fun u v hu hv ne => ?_,fun v h => ?_⟩
  · rcases h with h|h
    · exact .inl h
    · exact .inr (F.inside v h.1)
  · rcases hu with rfl|hu <;> rcases hv with rfl|hv
    · exact False.elim (ne rfl)
    · exact (cmp hv).symm
    · exact cmp hu
    · rcases F.order u v hu.1 hv.1 ne with east|west
      · exact .inl ⟨old_lt x (distinct hu.1) (distinct hv.1) east.1,old_lt y (distinct hv.1) (distinct hu.1) east.2⟩
      · exact .inr ⟨old_lt x (distinct hv.1) (distinct hu.1) west.1,old_lt y (distinct hu.1) (distinct hv.1) west.2⟩
  · rcases h with rfl|sv
    · exact ⟨_,Or.inl rfl,Or.inl rfl⟩
    have nz : v≠z := fun e => fresh (e ▸ sv)
    obtain ⟨u,fu,hu⟩ := F.covers v sv
    by_cases keep : remains front x l r u
    · refine ⟨u,Or.inr keep,?_⟩
      rcases hu with rfl|dom
      · exact Or.inl rfl
      · exact .inr ⟨old_lt x (distinct fu) nz dom.1,old_lt y (distinct fu) nz dom.2⟩
    · have lo : x l<x u := lt_of_not_ge (fun h => keep ⟨fu,Or.inl h⟩)
      have hi : x u<x r := lt_of_not_ge (fun h => keep ⟨fu,Or.inr h⟩)
      have hx : x u≤x v := hu.elim (fun h => h ▸ le_rfl) (fun h => h.1.le)
      have hy : y u≤y v := hu.elim (fun h => h ▸ le_rfl) (fun h => h.2.le)
      exact ⟨z,Or.inl rfl,Or.inr ⟨above x nz (lo.trans_le hx),above y nz ((F.ylt fu right hi).trans_le hy)⟩⟩

end Frontier

end MostLikelyDelaunay.GridInsertion
