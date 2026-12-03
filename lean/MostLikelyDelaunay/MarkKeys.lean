-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CellFresh
import MostLikelyDelaunay.LayoutFrameTools

namespace MostLikelyDelaunay.MarkKeys
open LayoutCode LayoutLists LayoutIndex LayoutFrameTools CellFresh

structure Key (α β : Type) [Rep α] where
  fallback : α
  value : α→β
  valid : α→Prop
  cmp : Op (α×α) Bool
  law : ∀ {u v},valid u → valid v → (cmp.val (u,v)=true ↔ value u=value v)

variable {α β : Type} [Rep α] [DecidableEq β] (S : Key α β)
private def takeFresh : Op (List α×ℕ) (List α) :=
  let x := (snd.pair fst).comp (nthD S.fallback)
  let rest:=((snd.add (konst 1)).pair fst).comp drop
  let check:=((x.pair rest).comp (allOn snd (notOp ((fst.L.pair snd).comp S.cmp))))
  choose check (x.comp CandidateLists.single) (konst [])

def distinct : Op (List α) (List α) :=
  (var.pair (LayoutCode.length.comp range)).comp (takeFresh S).flatE

private def atIndex (xs : List α) (i : ℕ) :=
  let x:=(xs.drop i).headD S.fallback
  if S.value x∉(xs.drop (i+1)).map S.value then [x] else []

private theorem at_eq (xs : List α) (i : ℕ) (ok : ∀ x∈xs,S.valid x) (hi : i<xs.length) :
    (takeFresh S).val (xs,i)=atIndex S xs i := by
  let x := (xs.drop i).headD S.fallback
  let ys := xs.drop (i+1)
  have hx : S.valid x := by
    have e : x=xs[i]:=by simp [x,List.headD_eq_head?_getD,List.head?_drop,hi]
    rw [e];exact ok _ (List.getElem_mem _)
  have goodY (y) (hy:y∈ys) : S.valid y:=ok _ (List.mem_of_mem_drop hy)
  let test := allOn (snd : Op (α×List α) (List α)) (notOp ((fst.L.pair snd).comp S.cmp))
  have spec : test.val (x,ys)=true ↔ ∀ y∈ys,S.value x≠S.value y := by
    dsimp only [test]
    rw [allOn_iff]
    apply forall_congr' ; intro y
    apply forall_congr' ; intro hy
    change (if S.cmp.val (x,y) then false else true)=true ↔ _
    simp [S.law hx (goodY y hy)]
  have noMatch : (∀ y∈ys,S.value x≠S.value y) ↔ S.value x∉ys.map S.value := by
    constructor
    · rintro H mem;obtain ⟨y,hy,eq⟩:=List.mem_map.mp mem;exact H y hy eq.symm
    · intro H y hy eq;exact H (List.mem_map.mpr ⟨y,hy,eq.symm⟩)
  change (if test.val (x,ys) then [x] else [])=if S.value x∉ys.map S.value then [x] else []
  simp only [spec,noMatch]

theorem read (xs : List α) (ok : ∀ x∈xs,S.valid x) :
    ((distinct S).val xs).map S.value=(xs.map S.value).dedup := by
  change ((List.range xs.length).flatMap (fun i=>(takeFresh S).val (xs,i))).map S.value=_
  have ea : (List.range xs.length).flatMap (fun i=>(takeFresh S).val (xs,i))=
      (List.range xs.length).flatMap (atIndex S xs) :=
    List.flatMap_congr fun i h=>at_eq S xs i ok (List.mem_range.mp h)
  rw [ea]
  clear ea ok
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,List.map_append,List.map_cons]
    have tailEq : (List.range xs.length).flatMap (fun x=>atIndex S (a::xs) x.succ)=
        (List.range xs.length).flatMap (atIndex S xs) := rfl
    rw [tailEq,ih]
    by_cases h:S.value a∈xs.map S.value
    · rw [List.dedup_cons_of_mem h]
      simp [atIndex,h]
    · rw [List.dedup_cons_of_notMem h]
      simp [atIndex,h]

omit [DecidableEq β] in
theorem length_le (xs : List α) : ((distinct S).val xs).length ≤ xs.length := by
  have one (i : ℕ) : ((takeFresh S).val (xs,i)).length ≤ 1 := by
    unfold takeFresh choose
    simp only [Op.comp,CandidateLists.single,cons,Op.pair,konst,var,id_eq]
    split <;> simp
  have bound (is : List ℕ) : (is.flatMap (fun i=>(takeFresh S).val (xs,i))).length ≤ is.length := by
    induction is with
    | nil=>rfl
    | cons i is ih=>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have hi := one i
      omega
  change ((List.range xs.length).flatMap (fun i=>(takeFresh S).val (xs,i))).length ≤ xs.length
  simpa only [List.length_range] using bound (List.range xs.length)

theorem proper_out (xs : List α) (ok : ∀ x∈xs,S.valid x) : ∀ x∈(distinct S).val xs,S.valid x := by
  intro p hp
  change p∈(List.range xs.length).flatMap _ at hp
  obtain ⟨i,hi,hit⟩:=List.mem_flatMap.mp hp
  have sz:=List.mem_range.mp hi
  change p∈(takeFresh S).val (xs,i) at hit
  rw [at_eq S _ _ ok sz] at hit
  dsimp only [atIndex] at hit
  split at hit
  · simp only [List.mem_singleton] at hit
    rw [hit]
    have e : (xs.drop i).headD S.fallback=xs[i]:=by simp [List.headD_eq_head?_getD,List.head?_drop,sz]
    rw [e];exact ok _ (List.getElem_mem _)
  · cases hit

end MostLikelyDelaunay.MarkKeys
