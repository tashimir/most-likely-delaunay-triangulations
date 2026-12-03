-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GridDrawingCheck

namespace MostLikelyDelaunay.GridOriginalEdges

open RoutingInput PlaneLayoutGrid

structure Inclusion {n m N M : ℕ} (g : Edges n m) (P : GridInput N M) where
  vertex : Fin n → Fin N
  edge : Fin m → Fin M
  vertex_injective : Function.Injective vertex
  edge_injective : Function.Injective edge
  ends : ∀ a, (P.g (edge a) = (vertex (g a).1,vertex (g a).2)) ∨
    (P.g (edge a) = (vertex (g a).2,vertex (g a).1))

variable {n m N M : ℕ} {g : Edges n m} {P : GridInput N M}

def restrict (I : Inclusion g P) : GridInput n m where
  g := g
  x v := P.x (I.vertex v)
  y v := P.y (I.vertex v)
  distinct _ _ h := I.vertex_injective (P.distinct h)
  loopless a eq := by
    apply P.loopless (I.edge a)
    rcases I.ends a with e|e <;> rw [e,eq]

private theorem transport (I : Inclusion g P) (a : Fin m) (s : ℚ) (h : 0≤s ∧ s≤1) :
    ∃ t : ℚ, (0≤t ∧ t≤1) ∧ (t=0 ∨ t=1 → s=0 ∨ s=1) ∧
    ∀ x : Fin N → ℕ, mix (x (P.g (I.edge a)).1) (x (P.g (I.edge a)).2) t =
      mix (x (I.vertex (g a).1)) (x (I.vertex (g a).2)) s := by
  rcases I.ends a with direct|back
  · exact ⟨s,h,id,fun x => by rw [direct]⟩
  · refine ⟨1-s,⟨by linarith [h.2],by linarith [h.1]⟩,?_,?_⟩
    · rintro (eq|eq)
      · right; linarith
      · left; linarith
    · intro x; rw [back]; dsimp [mix]; ring

theorem plane (I : Inclusion g P) (ok : meetsOnlyAtEnds P) : meetsOnlyAtEnds (restrict I) := by
  intro a b ne s t s0 s1 t0 t1 x y
  obtain ⟨u,hu,s',move⟩ := transport I a s ⟨s0,s1⟩
  obtain ⟨v,hv,t',move'⟩ := transport I b t ⟨t0,t1⟩
  have hit := ok _ _ (I.edge_injective.ne ne) u v hu.1 hu.2 hv.1 hv.2
    (by rw [move P.x,move' P.x]; exact x) (by rw [move P.y,move' P.y]; exact y)
  exact ⟨s' hit.1,t' hit.2⟩

theorem coordinate_bound (I : Inclusion g P) (L : ℕ) (h : ∀ v,P.x v≤L ∧ P.y v≤L) :
    ∀ v,(restrict I).x v≤L ∧ (restrict I).y v≤L := fun v => h (I.vertex v)

end MostLikelyDelaunay.GridOriginalEdges
