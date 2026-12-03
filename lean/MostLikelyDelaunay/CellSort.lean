-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LayoutFrameTools
import MostLikelyDelaunay.CandidateLists
import MostLikelyDelaunay.PackedBase
import MostLikelyDelaunay.PlaneLayoutOrder

namespace MostLikelyDelaunay.CellSort
open WordMachine LayoutCode LayoutLists LayoutIndex
open LayoutFrameTools CompileLists CompilePair
open Fold (state thenDo)
variable {α : Type} [Rep α]

private def pivot (cmp : Op (α×α) Bool) : Op (α×List α) ℕ :=
  ((konst true).pair cmp.mapE).comp (idx CandidateLists.boolInject)

private def insertion (cmp : Op (α×α) Bool) : Op (α×List α) (List α) :=
  let whereTo:=(pivot cmp).pair snd
  ((whereTo.comp takeOp).pair ((fst.pair (whereTo.comp drop)).comp cons)).comp app

omit [Rep α] in
private theorem cut (b : α→α→Bool) (x : α) (xs : List α) :
    let i:=(xs.map (b x)).idxOf true
    xs.take i ++ x :: xs.drop i = PlaneLayoutOrder.insert b x xs := by
  induction xs with
  | nil=>rfl
  | cons y ys ih=>
    dsimp only at ih ⊢
    cases h:b x y <;> simp [PlaneLayoutOrder.insert,h,ih]

theorem insert_value (cmp : Op (α×α) Bool) (x : α) (xs : List α) :
    (insertion cmp).val (x,xs)=PlaneLayoutOrder.insert (fun a b=>cmp.val (a,b)) x xs := by
  change takeOp.val ((xs.map (fun y=>cmp.val (x,y))).idxOf true,xs) ++ x::xs.drop _ = _
  rw [take_value]
  exact cut (fun a b=>cmp.val (a,b)) x xs

private def add (cmp : Op (α×α) Bool) :=
  ForestWalkCore.feed join ((snd.pair fst).comp (insertion cmp)).tm

private theorem add_value (cmp : Op (α×α) Bool) (xs : List α) (x : α) :
    (execute (add cmp) (enc xs) (enc x)).val =
      enc (PlaneLayoutOrder.insert (fun a b=>cmp.val (a,b)) x xs) := by
  rw [add,ForestWalkCore.fed,join_ok]
  change (execute _ (enc (xs,x)) []).val=_
  rw [((snd.pair fst).comp (insertion cmp)).run]
  exact congrArg enc (insert_value cmp x xs)

private theorem perm_len {l r : List α} (h : l.Perm r) :
    (pack enc l).length=(pack enc r).length := by
  induction h with
  | nil=>rfl
  | cons a _ h=>rw [PackedBase.record_size,PackedBase.record_size,h]
  | swap a b t=>simp only [PackedBase.record_size];omega
  | trans _ _ h k=>exact h.trans k

omit [Rep α] in
private theorem accumulated (b : α→α→Bool) (l s : List α) :
    (l.foldl (fun acc x=>PlaneLayoutOrder.insert b x acc) s).Perm (l++s) := by
  induction l generalizing s with
  | nil=>simp
  | cons a l ih=>
    rw [List.foldl_cons]
    exact ((ih _).trans ((PlaneLayoutOrder.insert_perm b a s).append_left l)).trans
      (List.perm_middle ..)

private def W : FaceCost.P := .times (.k 3) (.plus .var (.k 1))
private def sortingMachine (cmp : Op (α×α) Bool) :=
  thenDo ((konst ([] : List α)).pair (rev (α:=α))).tm (Fold.machine (add cmp) W)

def sort (cmp : Op (α×α) Bool) : Op (List α) (List α) where
  val:=PlaneLayoutOrder.columns (fun a b=>cmp.val (a,b))
  tm:=sortingMachine cmp
  run xs:=by
    let b:=fun a c=>cmp.val (a,c)
    let f:=fun (s : List α) (a : α)=>PlaneLayoutOrder.insert b a s
    have h:=Fold.exact_fold (@enc (List α) _) (@enc α _) f (add cmp) W (add_value cmp) [] xs.reverse
    have bound (pre rest : List α) (he:xs.reverse=pre++rest) :
        (state enc enc (pre.foldl f []) rest).length ≤ W.atN ((state enc enc ([] : List α) xs.reverse).length+xs.reverse.length) := by
      have same:=perm_len (accumulated b pre [])
      rw [List.append_nil] at same
      change (pairWord (pack enc (pre.foldl f [])) (pack enc rest)).length ≤ 3*((pairWord [] (pack enc xs.reverse)).length+xs.reverse.length+1)
      rw [PackedBase.pair_size,PackedBase.pair_size,same,he,pack_append,List.length_append]
      simp only [List.length_nil];omega
    have folded : xs.reverse.foldl f []=PlaneLayoutOrder.columns b xs := by
      clear h bound
      rw [List.foldl_reverse]
      induction xs with
      | nil=>rfl
      | cons a xs ih=>change PlaneLayoutOrder.insert b a (_)=PlaneLayoutOrder.insert b a (_);rw [ih]
    rw [sortingMachine,thenDo,Compose.exact_result,((konst ([] : List α)).pair (rev (α:=α))).run]
    change (execute _ (state enc enc ([] : List α) xs.reverse) []).val=_
    rw [h bound,folded]

end MostLikelyDelaunay.CellSort
