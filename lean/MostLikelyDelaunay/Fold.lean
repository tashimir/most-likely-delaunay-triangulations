-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.Iterate
import MostLikelyDelaunay.CompileLists

namespace MostLikelyDelaunay.Fold
open WordMachine CompilePair CompileLists TMRegisterScan GraphScan
open CompileStructural FaceCost

def side (b : Bool) := GraphScan.machine (project b)
def call (l r op : Machine) := KeepLeft.machine r (Compose.machine l op)
def thenDo := Compose.machine
theorem halves (b : Bool) (x y : Word) : (execute (side b) (pairWord x y) []).val=if b then x else y := project_ok b x y
theorem invoke (l r op : Machine) (x : Word) : (execute (call l r op) x []).val=
    (execute op (execute l x []).val (execute r x []).val).val := by rw [call,KeepLeft.exact_result,Compose.exact_result]

def sizePass : Pass 1 where
  move q b:=if q=0 then (if b then 1 else 0,if b then none else some true) else (0,none)
  finish _:=none

private theorem countOne (w tail : Word) : scan sizePass 0 (record w++tail)=true::scan sizePass 0 tail := by
  induction w with
  | nil=>rfl
  | cons a w ih=>exact ih

theorem count (a : Encoding α) (xs : List α) :
    (execute (GraphScan.machine sizePass) (pack a xs) []).val=List.replicate xs.length true := by
  rw [execute_scan]
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change scan _ 0 (record (a x)++pack a xs)=List.replicate (xs.length+1) true
    rw [countOne,ih,List.replicate_succ]

def state (acc : Encoding α) (item : Encoding β) (v : α) (xs : List β) := pairWord (acc v) (pack item xs)
def headM := thenDo (side false) (side true)
def tailM := thenDo (side false) (side false)
def step (op : Machine) := call (call (side true) headM op) tailM CompilePair.join

theorem one (acc : Encoding α) (item : Encoding β) (f : α→β→α) (op : Machine)
    (h : ∀ v x,(execute op (acc v) (item x)).val=acc (f v x)) (v : α) (x : β) (xs : List β) :
    (execute (step op) (state acc item v (x::xs)) []).val=state acc item (f v x) xs := by
  have repr : state acc item v (x::xs)=pairWord (acc v) (pairWord (item x) (pack item xs)):=rfl
  rw [repr,step,invoke,invoke,headM,tailM,thenDo]
  simp only [Compose.exact_result,halves,ite_true,Bool.false_eq_true,ite_false,h,join_ok,state]

def machine (op : Machine) (W : P) := thenDo
    (KeepLeft.machine (thenDo (side false) (GraphScan.machine sizePass)) (Iterate.machine (step op) W))
    (side true)

theorem exact_fold (acc : Encoding α) (item : Encoding β) (f : α→β→α) (op : Machine) (W : P)
    (h : ∀ v x,(execute op (acc v) (item x)).val=acc (f v x)) (v : α) (xs : List β)
    (bounded : ∀ pre rest,xs=pre++rest →
      (state acc item (pre.foldl f v) rest).length≤W.atN ((state acc item v xs).length+xs.length)) :
    (execute (machine op W) (state acc item v xs) []).val=acc (xs.foldl f v) := by
  let trace (i:ℕ):=state acc item ((xs.take i).foldl f v) (xs.drop i)
  have nxt (i : ℕ) (hi : i<xs.length) :
      (execute (step op) (trace i) []).val=trace (i+1) := by
    have split : xs.drop i=xs[i]::xs.drop (i+1) := (List.getElem_cons_drop ..).symm
    unfold trace
    have more : xs.take (i+1)=xs.take i++[xs[i]] := by rw [List.take_add_one,List.getElem?_eq_getElem hi];rfl
    rw [split,one acc item f op h,more,List.foldl_append];rfl
  let r:=List.replicate xs.length true
  have run:=Iterate.trace (step op) W (state acc item v xs) r trace (by simp [trace])
    (fun i hi=>nxt i (by simpa [r] using hi)) (fun i _=>by
      simpa [trace,r] using bounded (xs.take i) (xs.drop i) (List.take_append_drop _ _).symm)
  rw [machine,thenDo,Compose.exact_result,KeepLeft.exact_result,Compose.exact_result]
  rw [show (execute (side false) (state acc item v xs) []).val=pack item xs from halves false _ _,count,←show r=List.replicate xs.length true from rfl,run]
  simp [trace,r,state,halves]

end MostLikelyDelaunay.Fold
