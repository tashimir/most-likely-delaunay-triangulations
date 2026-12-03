-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellSort
import MostLikelyDelaunay.PlaneLayoutColumnCost

namespace MostLikelyDelaunay.ArmSort

private theorem insert_split (cmp : α→α→Bool) (x : α) (pre post : List α)
    (h : ∀ b∈pre,cmp x b=false) (k : ∀ b∈post,cmp x b=true) :
    PlaneLayoutOrder.insert cmp x (pre++post)=pre++x::post := by
  induction pre with
  | nil =>
    cases post with
    | nil=>rfl
    | cons a l=>simp [PlaneLayoutOrder.insert,k]
  | cons a l ih=>
    simp only [List.cons_append,PlaneLayoutOrder.insert,h a (.head _),Bool.false_eq_true,ite_false]
    rw [ih (fun b hb=>h b (.tail _ hb))]

theorem agrees (cmp : α→α→Bool) (trans : ∀ a b c,cmp a b→cmp b c→cmp a c)
    (total : ∀ a b,cmp a b || cmp b a) (xs : List α) :
    PlaneLayoutOrder.columns cmp xs=xs.mergeSort cmp := by
  induction xs with
  | nil=>simp [PlaneLayoutOrder.columns]
  | cons x xs ih=>
    obtain ⟨pre,post,h,k,r⟩:=List.mergeSort_cons trans total x xs
    have sorted:=List.pairwise_mergeSort trans total (x::xs)
    rw [h] at sorted
    have tail:= (List.pairwise_append.mp sorted).2.1
    rw [PlaneLayoutOrder.columns,ih,k,h]
    exact insert_split _ _ _ _ (fun b hb=>by simpa using r b hb)
      (fun _ hb=>List.rel_of_pairwise_cons tail hb)

end MostLikelyDelaunay.ArmSort
