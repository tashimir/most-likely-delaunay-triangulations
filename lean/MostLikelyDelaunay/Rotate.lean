-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.MapEnv
import MostLikelyDelaunay.ForestEquality
import MostLikelyDelaunay.PrecisionWords

namespace MostLikelyDelaunay.Rotate
open WordMachine CompilePair CompileLists Fold PrecisionWords
open GraphScan (Pass scan prepend)
open TMRegisterScan (record)

private def boundary (seen : Bool) : Fin 12 := if seen then 1 else 0
private def body (seen emit : Bool) : Fin 12 :=
  if seen then (if emit then 7 else 6) else (if emit then 5 else 4)
private def send (after seen hit : Bool) := if after then seen else !seen && !hit

private def pass (after : Bool) : Pass 11 where
  move q b:=match q.val with
    | 0=>(2,none)
    | 1=>(3,none)
    | 2=>(body b (send after false b),none)
    | 3=>(body true (send after true b),none)
    | 4=>((if b then 8 else 0),none)
    | 5=>((if b then 9 else 0),some b)
    | 6=>((if b then 10 else 1),none)
    | 7=>((if b then 11 else 1),some b)
    | 8=>(4,none)
    | 9=>(5,some b)
    | 10=>(6,none)
    | _=>(7,some b)
  finish _:=none

private theorem payload (after seen emit : Bool) (w tail : Word) :
    scan (pass after) (body seen emit) (record w++tail)=
    (if emit then record w else [])++scan (pass after) (boundary seen) tail := by
  induction w with
  | nil=>cases seen <;> cases emit <;> rfl
  | cons b bs ih=>
    cases seen <;> cases emit <;> cases b <;>
      simp only [record,List.cons_append,scan,body,pass,prepend,Option.elim,
        Bool.false_eq_true,ite_false,ite_true] at ih ⊢ <;> simp_all

private def tag (key w : Word) := decide (key=w)::w
private def one := cat (call (side true) (side false) ForestEquality.machine) (side false)
private theorem one_ok (k w : Word) : (execute one (pairWord k w) []).val=tag k w := by
  simp only [one,cat_ok,invoke,halves,ite_true,Bool.false_eq_true,ite_false,ForestEquality.exact_eq]
  rfl

private def tagged := MapEnv.machine one
private theorem tagged_ok (k : Word) (xs : List Word) :
    (execute tagged (pairWord k (pack id xs)) []).val=pack id (xs.map (tag k)) :=
  MapEnv.exact_map id id id tag one one_ok k xs

private theorem item (after seen hit : Bool) (w tail : Word) :
    scan (pass after) (boundary seen) (record (hit::w)++tail)=
    (if send after seen hit then record w else [])++scan (pass after) (boundary (seen||hit)) tail := by
  have h:=payload after (seen||hit) (send after seen hit) w tail
  cases seen <;> cases hit <;> exact h

private theorem past (after : Bool) (k : Word) (xs : List Word) :
    scan (pass after) (boundary true) (pack id (xs.map (tag k)))=if after then pack id xs else [] := by
  induction xs with
  | nil=>cases after <;> rfl
  | cons x xs ih=>
    change scan _ _ (record (decide (k=x)::x)++pack id (xs.map (tag k)))=_
    rw [item]
    rw [Bool.true_or,ih]
    cases after <;> rfl

private theorem split (after : Bool) (k : Word) (pre post : List Word) (h : k∉pre) :
    scan (pass after) (boundary false) (pack id ((pre++k::post).map (tag k)))=
    if after then pack id post else pack id pre := by
  induction pre with
  | nil=>
    change scan _ _ (record (decide (k=k)::k)++pack id (post.map (tag k)))=_
    rw [show decide (k=k)=true by simp,item,Bool.false_or,past]
    cases after <;> rfl
  | cons x xs ih=>
    have ne:k≠x:=fun e=>h (by simp [e])
    have tail:k∉xs:=fun mem=>h (.tail _ mem)
    change scan _ _ (record (decide (k=x)::x)++pack id ((xs++k::post).map (tag k)))=_
    rw [show decide (k=x)=false by simp [ne],item,Bool.false_or,ih tail]
    cases after <;> rfl

def machine := thenDo tagged (cat (GraphScan.machine (pass true)) (GraphScan.machine (pass false)))

theorem first_cut (k : Word) (pre post : List Word) (h:k∉pre) :
    (execute machine (pairWord k (pack id (pre++k::post))) []).val=pack id (post++pre) := by
  rw [machine,thenDo,Compose.exact_result,tagged_ok,cat_ok,GraphScan.execute_scan,GraphScan.execute_scan]
  change scan _ (boundary false) _++scan _ (boundary false) _=_
  rw [split true k pre post h,split false k pre post h,pack_append]
  rfl

end MostLikelyDelaunay.Rotate
