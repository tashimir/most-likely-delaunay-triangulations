-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarCells

namespace MostLikelyDelaunay.GridCollarMesh

open GridTriangularCollar Node Side GridCollarCells
open GridDiskStars (graph Mesh)

variable {D V F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq F] (M : MapData D V F)

def vertexNames : Node V D F ≃ V ⊕ D ⊕ F where
  toFun | old u => .inl u | corner d => .inr (.inl d) | hub f => .inr (.inr f)
  invFun | .inl u => old u | .inr (.inl d) => corner d | .inr (.inr f) => hub f
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _|(_|_) <;> rfl

instance [Fintype V] [Fintype D] [Fintype F] : Fintype (Node V D F) :=
  Fintype.ofEquiv _ vertexNames.symm

variable [Fintype D]

theorem adjacent (p : D × Side) : graph (edges M) (start M p) (start M (next p)) :=
  Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩

theorem symmetry {x y : Node V D F} (h : graph (edges M) x y) : graph (edges M) y x := by
  simpa only [graph,Finset.pair_comm y x] using h

theorem triangle_closed {z : D × Fin 3} {a b : Node V D F}
    (ha : a∈triangle M z) (hb : b∈triangle M z) (ne : a≠b) : graph (edges M) a b := by
  obtain ⟨d,k⟩ := z
  let p : D × Side := (d, if k=0 then ab else if k=1 then ac' else hc)
  have h : physical M p = triangle M (d,k) := by fin_cases k <;> rfl
  rw [←h,physical_eq] at ha hb
  have e1 := adjacent M p
  have e2 := adjacent M (next p)
  have e3 := adjacent M (next (next p))
  rw [face_three] at e3
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | contradiction | assumption | apply symmetry M; assumption

abbrev OldAdj (a b : V) := ∃ d,M.tail d=a ∧ M.tail (M.rev d)=b

theorem connected (faces : Function.Surjective M.face)
    (oldPaths : ∀ a b,Relation.ReflTransGen (OldAdj M) a b) (x y : Node V D F) :
    Relation.ReflTransGen (graph (edges M)) x y := by
  have reversePath {a b} (p : Relation.ReflTransGen (graph (edges M)) a b) :
      Relation.ReflTransGen (graph (edges M)) b a := by
    induction p with
    | refl => exact .refl
    | tail _ edge ih => exact (Relation.ReflTransGen.single (symmetry M edge)).trans ih
  have link (p : Node V D F) : ∃ v,Relation.ReflTransGen (graph (edges M)) p (old v) := by
    cases p with
    | old u => exact ⟨u,.refl⟩
    | corner d => exact ⟨M.tail d,.single (adjacent M (d,ca))⟩
    | hub f =>
      obtain ⟨d,rfl⟩ := faces f
      exact ⟨_,(Relation.ReflTransGen.single (adjacent M (d,hc))).tail (adjacent M (d,ca))⟩
  have middle {a b : V} (p : Relation.ReflTransGen (OldAdj M) a b) :
      Relation.ReflTransGen (graph (edges M)) (old a) (old b) := by
    induction p with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨d,rfl,rfl⟩ := h
      exact ih.tail (adjacent M (d,ab))
  obtain ⟨a,p⟩ := link x
  obtain ⟨b,q⟩ := link y
  exact (p.trans (middle (oldPaths a b))).trans (reversePath q)

variable [Fintype V] [Fintype F]

omit [DecidableEq D] [DecidableEq V] [DecidableEq F] in
theorem vertex_count : Fintype.card (Node V D F)=Fintype.card V+Fintype.card D+Fintype.card F := by
  rw [Fintype.card_congr vertexNames]
  simp [Nat.add_assoc]

def disk (simple : ∀ d e, M.tail d=M.tail e → M.tail (M.rev d)=M.tail (M.rev e) → d=e)
    (faces : Function.Surjective M.face) (oldPaths : ∀ a b,Relation.ReflTransGen (OldAdj M) a b)
    (euler : 2*(Fintype.card V+Fintype.card F)=Fintype.card D+4) (outer : D × Fin 3) :
    Mesh (Node V D F) where
  vertices := Finset.univ
  edges := edges M
  faces := (triangles M).erase (triangle M outer)
  edgeSize _ he := by obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he; exact edge_size M p
  faceSize _ ht := by obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ht); exact triangle_size M p
  edgeVerts _ _ _ _ := Finset.mem_univ _
  faceVerts _ _ _ _ := Finset.mem_univ _
  closed _ ht _ ha _ hb ne := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ht)
    exact triangle_closed M ha hb ne
  connected a _ b _ := connected M faces oldPaths a b
  euler := by
    rw [Finset.card_univ,vertex_count]
    have e := edge_count M simple
    have f := triangle_count M
    have eq := Finset.card_erase_add_one (s:=triangles M) (a:=triangle M outer)
      (Finset.mem_image.mpr ⟨outer,Finset.mem_univ _,rfl⟩)
    omega

end MostLikelyDelaunay.GridCollarMesh
