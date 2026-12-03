-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskTrim

namespace MostLikelyDelaunay.GridDiskFan

open GridDiskStars
variable {V : Type} [DecidableEq V]

def Exterior (T : Faces V) (v : V) (ns : List V) (l r : V) :=
  ∃ mid, (Sector l r ns mid ∨ Sector l r ns.reverse mid) ∧ Link T v (path l (mid++[r]))

def Interior (T : Faces V) (v : V) (ns : List V) :=
  ∃ first rest, ns=first::rest ∧ Link T v (ring first rest)

omit [DecidableEq V] in
theorem flip_sector {l r : V} {ns mid : List V} (h : Sector l r ns mid) :
    Sector r l ns.reverse mid.reverse := by
  obtain ⟨p,s,rfl,order⟩ := h
  have cut : p.reverse++s.reverse=r::mid.reverse := by simpa using congrArg List.reverse order
  have eq : p.reverse++(s.reverse++[l])=r::(mid.reverse++[l]) := by rw [←List.append_assoc,cut]; rfl
  simpa using align (s.reverse++[l]) p.reverse _ _ _ eq

omit [DecidableEq V] in
theorem flip_chart {T : Faces V} {v l r : V} {ns : List V} (h : Exterior T v ns l r) :
    Exterior T v ns r l := by
  obtain ⟨mid,stored,link⟩ := h
  refine ⟨mid.reverse,?_,fun a b => (link _ _).trans (reverse_path _ _ _ a b)⟩
  rcases stored with f|r
  · exact Or.inr (flip_sector f)
  · exact Or.inl (by simpa using flip_sector r)

omit [DecidableEq V] in
private theorem side_vertices {z : V} {xs : List V} {u v : V} (h : ring z xs u v) :
    u∈z::xs ∧ v∈z::xs := by
  have p := endpoints h
  simp only [List.mem_cons,List.mem_append] at *
  tauto

def without (z : V) (ns : List V) := ns.filter (fun x => decide (x≠z))

theorem without_of_absent {z : V} {ns : List V} (h : z∉ns) : without z ns=ns :=
  List.filter_eq_self.mpr (fun _ hm => decide_eq_true (fun e => h (e ▸ hm)))

theorem unaffected_interior {T : Faces V} {v z : V} {ns : List V} (alive : v≠z)
    (away : z∉ns) (chart : Interior T v ns) : Interior (erase T z) v (without z ns) := by
  rw [without_of_absent away]
  obtain ⟨x,xs,rfl,h⟩ := chart
  exact ⟨x,xs,rfl,unchanged alive (fun a b p => ⟨fun e => away (e ▸ (side_vertices p).1),
    fun e => away (e ▸ (side_vertices p).2)⟩) h⟩

theorem unaffected_exterior {T : Faces V} {v z l r : V} {ns : List V} (alive : v≠z)
    (away : z∉ns) (chart : Exterior T v ns l r) : Exterior (erase T z) v (without z ns) l r := by
  rw [without_of_absent away]
  obtain ⟨mid,stored,h⟩ := chart
  have absent : z∉l::(mid++[r]) :=
    stored.elim (fun f hz => away ((sector_members f _).2 hz))
      (fun b hz => away (List.mem_reverse.mp ((sector_members b _).2 hz)))
  refine ⟨mid,stored,unchanged alive (fun a b p => ?_) h⟩
  exact ⟨fun e => absent (e ▸ (endpoints p).1),fun e => absent (e ▸ (endpoints p).2)⟩

theorem update_right {T : Faces V} {v z l r : V} {ns : List V} (alive : v≠z)
    (separate : r≠l) (sp : ns.Nodup) (chart : Exterior T v ns l z) (face : T v z r) :
    Exterior (erase T z) v (without z ns) l r := by
  obtain ⟨mid,stored,link⟩ := chart
  obtain ⟨rest,_,s,h⟩ := trim_boundary alive separate sp stored link face
  exact ⟨rest,s,h⟩

theorem update_left {T : Faces V} {v z l r : V} {ns : List V} (alive : v≠z)
    (separate : l≠r) (sp : ns.Nodup) (chart : Exterior T v ns z r) (face : T v z l) :
    Exterior (erase T z) v (without z ns) l r :=
  flip_chart (update_right alive separate sp (flip_chart chart) face)

theorem update_interior {T : Faces V} {v z l r : V} {ns : List V} (alive : v≠z) (separate : l≠r)
    (sp : ns.Nodup) (has : z∈ns) (chart : Interior T v ns) (leftFace : T v z l) (rightFace : T v z r) :
    Exterior (erase T z) v (without z ns) l r := by
  obtain ⟨p,s,eq⟩ := List.mem_iff_append.mp has
  obtain ⟨first,rest,order,cert⟩ := chart
  have initial : Link T v (ring z (s++p)) := by
    cases p with
    | nil =>
      have h : first::rest=z::s := order.symm.trans eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj h; simpa using cert
    | cons x xs =>
      have h : first::rest=x::(xs++z::s) := order.symm.trans eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact fun a b => (cert a b).trans (rotate_ring _ _ _ _ _ _)
  rw [eq] at sp ⊢
  exact exposed_link v z l r p s alive sp separate initial leftFace rightFace

end MostLikelyDelaunay.GridDiskFan
