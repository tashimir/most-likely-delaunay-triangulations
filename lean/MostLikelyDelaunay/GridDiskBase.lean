-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskConnectivity

namespace MostLikelyDelaunay.GridDiskStars

variable {V : Type}

theorem no_interior_of_end_edge (l r : V) (ms : List V) (simple : (l::(ms++[r])).Nodup)
    (adjacent : path l (ms++[r]) l r) : ms=[] := by
  cases ms with
  | nil => rfl
  | cons x xs =>
    have rest := List.nodup_cons.mp simple
    have nr := (List.nodup_append.mp (by exact rest.2 : (x::xs++[r]).Nodup)).2.2
    rcases adjacent with (⟨_,h⟩|⟨h,_⟩)|later
    · exact (nr _ List.mem_cons_self _ List.mem_cons_self h.symm).elim
    · exact (rest.1 (h ▸ List.mem_cons_self)).elim
    · exact (rest.1 (endpoints later).1).elim

private theorem closed_walk {G : V → V → Prop} {u v : V} {inside : V → Prop}
    (h : Relation.ReflTransGen G u v) (base : inside u)
    (close : ∀ x y, inside x → G x y → inside y) : inside v := by
  induction h with
  | refl => exact base
  | tail _ e ih => exact close _ _ ih e

theorem triangle_is_terminal (G : V → V → Prop) (T : Faces V) (a z b : V) (As Bs : List V)
    (cyclic : ∀ x y w, T x y w ↔ T y w x) (face : T z b a)
    (atA : Link T a (path z (As++[b]))) (atB : Link T b (path a (Bs++[z])))
    (simpleA : (z::(As++[b])).Nodup) (simpleB : (a::(Bs++[z])).Nodup)
    (nbrA : ∀ x, G a x → x∈z::(As++[b])) (nbrB : ∀ x, G b x → x∈a::(Bs++[z]))
    (nbrZ : ∀ x, G z x → x=a ∨ x=b) {v : V} (connected : Relation.ReflTransGen G a v) (alive : v≠z) :
    v=a ∨ v=b := by
  have bface := (cyclic _ _ _).1 face
  have aface := (cyclic _ _ _).1 bface
  have aEdge := (atA _ _).1 aface
  have bEdge := (atB _ _).1 bface
  have hA := no_interior_of_end_edge _ _ _ simpleA aEdge
  have hB := no_interior_of_end_edge _ _ _ simpleB bEdge
  subst As; subst Bs
  have inTri : v=a ∨ v=z ∨ v=b := by
    apply closed_walk connected (Or.inl rfl : a=a ∨ a=z ∨ a=b)
    intro x y hx e
    rcases hx with rfl|rfl|rfl
    · exact Or.inr (by simpa using nbrA _ e)
    · rcases nbrZ _ e with eq|eq
      · exact Or.inl eq
      · exact Or.inr (Or.inr eq)
    · rcases List.mem_cons.mp (nbrB _ e) with eq|more
      · exact Or.inl eq
      · exact Or.inr (Or.inl (List.mem_singleton.mp more))
  exact inTri.imp_right (fun e => e.resolve_left alive)

end MostLikelyDelaunay.GridDiskStars
