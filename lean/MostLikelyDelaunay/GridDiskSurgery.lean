-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskOutline

namespace MostLikelyDelaunay.GridDiskStars

open GridDiskFan
variable {V : Type} [DecidableEq V]

def BorderCharts (T : Faces V) (rot : V → List V) (boundary : List V) :=
  ∀ v∈boundary, ∀ a b, a≠b → contour boundary v a → contour boundary v b → Exterior T v (rot v) a b

def InnerCharts (T : Faces V) (rot : V → List V) (active boundary : List V) :=
  ∀ v∈active, v∉boundary → Interior T v (rot v)

structure Cut (V : Type) where
  before : List V
  l : V
  z : V
  r : V
  after : List V
  mid : List V

namespace Cut

def old (c : Cut V) := c.before++c.l::c.z::c.r::c.after
def new (c : Cut V) := c.before++c.l::(c.mid++c.r::c.after)
def complementary (c : Cut V) := c.after++c.before
def around (c : Cut V) := c.l::(c.mid++[c.r])

structure Fan (c : Cut V) (T : Faces V) (rot : V → List V) : Prop where
  oldNodup : c.old.Nodup
  fanNodup : c.around.Nodup
  newEntries : ∀ x∈c.mid, x∉c.old
  forward : ∀ x, x∈rot c.z ↔ x∈c.around
  link : Link T c.z (path c.l (c.mid++[c.r]))
  rotations : ∀ x,(rot x).Nodup
  symmetric : ∀ x y,y∈rot x → x∈rot y
  first : ∀ x y z,T x y z → T y x z

variable {c : Cut V} {T : Faces V} {rot : V→List V}

omit [DecidableEq V] in
theorem complementary_simple (ok : c.old.Nodup) : (c.r::(c.complementary++[c.l])).Nodup := by
  have rotated : ((c.l::c.z::c.r::c.after)++c.before).Nodup := List.perm_append_comm.nodup_iff.1 ok
  change (c.l::c.z::c.r::c.complementary).Nodup at rotated
  have front : (c.l::c.r::c.complementary).Nodup := by
    apply List.nodup_cons.mpr
    have h := List.nodup_cons.mp rotated
    exact ⟨fun e => h.1 (.tail _ e),(List.nodup_cons.mp h.2).2⟩
  exact List.perm_append_comm.nodup_iff.1 (show ([c.l]++(c.r::c.complementary)).Nodup from front)

omit [DecidableEq V] in
theorem old_short (ok : c.old.Nodup) : (c.l::([c.z]++[c.r])).Nodup ∧ c.z∉c.r::c.complementary := by
  have rotated : ((c.l::c.z::c.r::c.after)++c.before).Nodup := List.perm_append_comm.nodup_iff.1 ok
  change (([c.l,c.z,c.r])++c.complementary).Nodup at rotated
  have short := (List.nodup_append.mp rotated).1
  have away := (List.nodup_cons.mp (List.nodup_cons.mp rotated).2).1
  exact ⟨short,away⟩

omit [DecidableEq V] in
theorem head_in (xs : List V) (u : V) : xs.headD u∈u::xs := by cases xs <;> simp

omit [DecidableEq V] in
private theorem head_contact (x y : V) (ls : List V) : path x (ls++[y]) x (ls.headD y) := by
  cases ls <;> exact Or.inl (Or.inl ⟨rfl,rfl⟩)

omit [DecidableEq V] in
private theorem pair_output {T : Faces V} {rot : List V} {v a b x y : V} (ab : a≠b)
    (A : a=x ∨ a=y) (B : b=x ∨ b=y)
    (make : x≠y → Exterior T v rot x y) : Exterior T v rot a b := by
  rcases A with rfl|rfl <;> rcases B with rfl|rfl
  · exact (ab rfl).elim
  · exact make ab
  · exact flip_chart (make ab.symm)
  · exact (ab rfl).elim

omit [DecidableEq V] in
private theorem head_reverse_in (xs : List V) (u : V) : xs.reverse.headD u∈u::xs := by simpa using head_in xs.reverse u

theorem left_chart (ok : Fan c T rot) (prior : BorderCharts T rot c.old) {a b : V}
    (ab : a≠b) (ea : contour c.new c.l a) (eb : contour c.new c.l b) :
    Exterior (erase T c.z) c.l (without c.z (rot c.l)) a b := by
  let moving := c.mid.headD c.r
  let fixed := c.complementary.reverse.headD c.r
  have out := complementary_simple ok.oldNodup
  obtain ⟨sh,ex⟩ := old_short ok.oldNodup
  have newN (v) := left_neighbours (p:=c.before) (s:=c.after) ok.fanNodup out v
  apply pair_output ab ((newN a).1 ea) ((newN b).1 eb)
  intro mf
  have alive : c.l≠c.z := by have h := (List.nodup_cons.mp sh).1; simp at h; exact h.1
  have fz : fixed≠c.z := fun e => ex (e ▸ head_reverse_in c.complementary c.r)
  have oldN (v) := left_neighbours (p:=c.before) (s:=c.after) sh out v
  have chart := prior c.l (by simp [old]) fixed c.z fz ((oldN _).2 (Or.inr rfl)) ((oldN _).2 (Or.inl rfl))
  have tri := ok.first _ _ _ ((ok.link _ _).2 (head_contact c.l c.r c.mid))
  exact flip_chart (update_right alive mf (ok.rotations _) chart tri)

theorem right_chart (ok : Fan c T rot) (prior : BorderCharts T rot c.old) {a b : V}
    (ab : a≠b) (ea : contour c.new c.r a) (eb : contour c.new c.r b) :
    Exterior (erase T c.z) c.r (without c.z (rot c.r)) a b := by
  let moving := c.mid.reverse.headD c.l
  let fixed := c.complementary.headD c.l
  have out := complementary_simple ok.oldNodup
  obtain ⟨sh,ex⟩ := old_short ok.oldNodup
  have newN (v) := right_neighbours (p:=c.before) (s:=c.after) ok.fanNodup out v
  apply pair_output ab ((newN a).1 ea) ((newN b).1 eb)
  intro mf
  have alive : c.r≠c.z := fun e => ex (e ▸ List.mem_cons_self)
  have lz : c.l≠c.z := by have h := (List.nodup_cons.mp sh).1; simp at h; exact h.1
  have fz : fixed≠c.z := by
    have q := head_in c.complementary c.l
    intro eq; rcases List.mem_cons.mp q with h|h
    · exact lz (h.symm.trans eq)
    · exact ex (.tail _ (eq ▸ h))
  have oldN (v) := right_neighbours (p:=c.before) (s:=c.after) sh out v
  have chart := prior c.r (by simp [old]) fixed c.z fz ((oldN _).2 (Or.inr rfl)) ((oldN _).2 (Or.inl rfl))
  have side := (reverse_path c.l c.r c.mid c.r moving).2 (head_contact c.r c.l c.mid.reverse)
  have tri := ok.first _ _ _ ((ok.link _ _).2 side)
  exact flip_chart (update_right alive mf (ok.rotations _) chart tri)

end Cut
end MostLikelyDelaunay.GridDiskStars
