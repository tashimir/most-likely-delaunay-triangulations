-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskStars

namespace MostLikelyDelaunay.GridDiskStars

variable {V : Type}

def avoid (G : V → V → Prop) (z : V) (u v : V) := G u v ∧ u≠z ∧ v≠z

theorem follow (G : V → V → Prop) (l : V) (ns : List V)
    (sides : ∀ a b, path l ns a b → G a b) :
    ∀ x∈l::ns, Relation.ReflTransGen G l x := by
  induction ns generalizing l with
  | nil => intro x hx; obtain rfl := List.mem_singleton.mp hx; exact .refl
  | cons v vs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|later
    · exact .refl
    · have lv : G l v := sides _ _ (.inl (.inl ⟨rfl,rfl⟩))
      exact (Relation.ReflTransGen.single lv).trans (ih v (fun _ _ e => sides _ _ (.inr e)) x later)

private theorem reverse_walk {G : V → V → Prop} (sym : ∀ u v, G u v → G v u) {a b : V}
    (h : Relation.ReflTransGen G a b) : Relation.ReflTransGen G b a := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact (Relation.ReflTransGen.single (sym _ _ edge)).trans ih

theorem bypass {G : V → V → Prop} {z l : V} {ns : List V}
    (symmetric : ∀ u v, G u v → G v u) (loopless : ∀ v, ¬G v v)
    (away : z∉l::ns) (around : ∀ v, G z v → v∈l::ns)
    (sides : ∀ u v, path l ns u v → G u v) {u v : V} (uz : u≠z) (vz : v≠z)
    (old : Relation.ReflTransGen G u v) : Relation.ReflTransGen (avoid G z) u v := by
  classical
  let p := fun x => if x=z then l else x
  have arc : ∀ a b, path l ns a b → avoid G z a b := by
    intro a b h; have inside := endpoints h
    exact ⟨sides _ _ h,fun e => away (e ▸ inside.1),fun e => away (e ▸ inside.2)⟩
  have out : ∀ a, G z a → Relation.ReflTransGen (avoid G z) l a :=
    fun a h => follow _ _ _ arc a (around a h)
  have sy : ∀ a b, avoid G z a b → avoid G z b a := fun a b h => ⟨symmetric _ _ h.1,h.2.2,h.2.1⟩
  have hop {a b} (h : G a b) : Relation.ReflTransGen (avoid G z) (p a) (p b) := by
    by_cases az : a=z <;> by_cases bz : b=z
    · subst a; subst b; exact (loopless _ h).elim
    · subst a; simpa [p,bz] using out b h
    · subst b; simpa [p,az] using reverse_walk sy (out a (symmetric _ _ h))
    · simpa [p,az,bz] using (Relation.ReflTransGen.single (show avoid G z a b from ⟨h,az,bz⟩))
  have lift {a b : V} (w : Relation.ReflTransGen G a b) :
      Relation.ReflTransGen (avoid G z) (p a) (p b) := by
    induction w with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans (hop e)
  simpa [p,uz,vz] using lift old

theorem cut_path (x : V) (xs : List V) (y : V) (ys : List V) (a b : V) :
    path x (xs++y::ys) a b ↔ path x (xs++[y]) a b ∨ path y ys a b := by
  induction xs generalizing x with
  | nil => simp [path]
  | cons w ws ih => simp only [List.cons_append,path,ih,or_assoc]

theorem rotate_ring (x z : V) (xs ys : List V) (a b : V) :
    ring x (xs++z::ys) a b ↔ ring z (ys++x::xs) a b := by
  simp only [ring,List.append_assoc,List.cons_append]
  rw [cut_path x xs z (ys++[x]),cut_path z ys x (xs++[z])]
  exact or_comm

theorem open_rotated {T : Faces V} {v z x : V} {before after : List V} (hv : v≠z)
    (avoid : z∉after++x::before) (link : Link T v (ring x (before++z::after))) :
    ∀ a rest, after++x::before=a::rest → Link (erase T z) v (path a rest) := by
  intro a rest eq
  apply open_interior hv (eq ▸ avoid)
  intro p q; rw [link p q,rotate_ring,←eq]

end MostLikelyDelaunay.GridDiskStars
