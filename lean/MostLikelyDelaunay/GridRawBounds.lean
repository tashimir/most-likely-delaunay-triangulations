-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridEdgeListGlobalWidth

namespace MostLikelyDelaunay.GridEdgeListProducer
open PlaneEmbeddingForest PlaneLayoutGrid RoutingInput

theorem used_labels {n} (es : List (Port n)) (present : ∀ v : Fin n,∃ e∈es,v=e.1 ∨ v=e.2) :
    n≤2*es.length := by
  let vs := es.flatMap (fun e => [e.1,e.2])
  have all : vs.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun v => by
    obtain ⟨e,mem,which⟩ := present v
    apply List.mem_toFinset.mpr
    exact List.mem_flatMap.mpr ⟨e,mem,by simpa using which⟩)
  have b := List.toFinset_card_le (l:=vs)
  rw [all,Finset.card_univ,Fintype.card_fin] at b
  simpa [vs,List.length_flatMap,Nat.mul_comm] using b

private theorem table_coordinates {n} (es : List (Port n)) (out : Output es) (success : compute es=some out) :
    ∃ ps,positions es=some ps ∧ ∀ v,(out.grid.x v,out.grid.y v)∈ps := by
  unfold compute at success
  cases e : positions es with
  | none => simp [e] at success
  | some ps =>
    refine ⟨ps,rfl,?_⟩
    rw [e] at success
    dsimp only [Bind.bind, Option.bind] at success
    split at success
    next len =>
      split at success
      next distinct =>
        split at success
        next loops =>
          split at success
          next ok =>
            cases Option.some.inj success
            intro v
            exact List.get_mem ps (v.cast len.symm)
          next => contradiction
        next => contradiction
      next => contradiction
    next => contradiction

theorem compute_width {n} (es : List (Port n)) (out : Output es) (ok : compute es=some out) :
    ∀ v,out.grid.x v<2^(15*n+4) ∧ out.grid.y v<2^(15*n+4) := by
  obtain ⟨ps,success,atV⟩ := table_coordinates _ _ ok
  exact fun v => positions_width es success (atV v)

theorem edge_bound {n} (es : List (Port n)) (out : Output es) (ok : compute es=some out)
    (present : ∀ v : Fin n,∃ e∈es,v=e.1 ∨ v=e.2) :
    ∀ v,out.grid.x v<2^(30*es.length+4) ∧ out.grid.y v<2^(30*es.length+4) := by
  have b := used_labels es present
  have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 15*n+4≤30*es.length+4)
  intro v
  exact ⟨((compute_width _ _ ok v).1).trans_le h,((compute_width _ _ ok v).2).trans_le h⟩

theorem cubic_present {n} (es : List (Port n)) (cubic : Cubic es.get) :
    ∀ v : Fin n,∃ e∈es,v=e.1 ∨ v=e.2 := by
  intro v
  by_contra! miss
  have low (i : Fin es.length) : (es.get i).1≠v := fun h => (miss _ (List.get_mem _ i)).1 h.symm
  have high (i : Fin es.length) : (es.get i).2≠v := fun h => (miss _ (List.get_mem _ i)).2 h.symm
  have h := cubic v
  have lo (i : Fin es.length) : decide ((es.get i).1=v)=false := decide_eq_false (low i)
  have hi (i : Fin es.length) : decide ((es.get i).2=v)=false := decide_eq_false (high i)
  unfold VisibilityOutline.ends at h
  simp only [lo,hi,List.filter_false,List.length_nil,Nat.zero_add] at h
  omega

theorem cubic_width {n} (es : List (Port n)) (out : Output es) (ok : compute es=some out)
    (cubic : Cubic es.get) :
    ∀ v,out.grid.x v<2^(30*es.length+4) ∧ out.grid.y v<2^(30*es.length+4) :=
  edge_bound es out ok (cubic_present es cubic)

end MostLikelyDelaunay.GridEdgeListProducer
