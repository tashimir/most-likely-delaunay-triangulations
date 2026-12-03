-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.MapEnv
import MostLikelyDelaunay.ForestEquality
import MostLikelyDelaunay.PrecisionWords
import MostLikelyDelaunay.ForestWalkCore

namespace MostLikelyDelaunay.PathScan
open WordMachine CompilePair GraphScan
open CompileUnary (flag)
open CompileLists (pack)
open Fold (thenDo side halves)
open EmptyMachine (fixed fixed_ok)
open PrecisionWords (mk mk_ok cat cat_ok)
open CompileFirst (binary run_binary)

def peek : Pass 1 where
  move q b:=(1, if q=0 then some b else none)
  finish q:=if q=0 then some false else none

def shift : Pass 1 where
  move q b:=(1,if q=0 then none else some b)
  finish _:=none

private theorem consumed (w : Word) : scan peek 1 w=[] ∧ scan shift 1 w=w := by
  induction w with
  | nil=>exact ⟨rfl,rfl⟩
  | cons b bs ih=>exact ⟨ih.1,congrArg (b::·) ih.2⟩

theorem head_ok (w : Word) : (execute (GraphScan.machine peek) w []).val=[w.headD false] := by
  rw [execute_scan]
  cases w with
  | nil=>rfl
  | cons b bs=>exact congrArg (b::·) (consumed bs).1

theorem tail_ok (w : Word) : (execute (GraphScan.machine shift) w []).val=w.tail := by
  rw [execute_scan]
  cases w with
  | nil=>rfl
  | cons b bs=>exact (consumed bs).2

abbrev Frame := Word×Bool×List Word
def acc (q : Frame) := pairWord q.1 (pairWord [q.2.1] (pack id q.2.2))
def update (v : Word) (s : List Word) : List Word :=
  if s.headD []=false::v then (true::v)::s.tail
  else if s.headD []=true::v then s.tail
  else (false::v)::s

def advance (q : Frame) (x : Word) : Frame :=
  if q.2.1 then q else if x.headD false then (q.1,false,update x.tail q.2.2)
  else (q.1,decide (q.1=x),q.2.2)

def top (b : Bool) (m : Machine) := thenDo m (side b)
private def before := side true
private def ev := side false
private def key := top true before
private def rest := top false before
private def found := top true rest
private def stk := top false rest
private def first := top true stk
private def more := top false stk
private def payload := thenDo ev (GraphScan.machine shift)
private def entry (b : Bool) := cat (fixed [b]) payload
private def test (b : Bool) := binary first (entry b) ForestEquality.machine
private def put (s : Machine) := mk key (mk (fixed [false]) s)
private def node := put (CompileSelect.choose (test false) (mk (entry true) more)
  (CompileSelect.choose (test true) more (mk (entry false) stk)))
private def tip := mk key (mk (binary key ev ForestEquality.machine) stk)
def step := ForestWalkCore.feed join (CompileSelect.choose found before
  (CompileSelect.choose (thenDo ev (GraphScan.machine peek)) node tip))

private theorem stackTop (s : List Word) (b : Bool) :
    (execute (side b) (pack id s) []).val=if b then s.headD [] else pack id s.tail := by
  cases s with
  | nil=>rw [show pack id ([] : List Word)=[] from rfl]
         cases b <;> exact (execute_scan (project _) [] []).trans rfl
  | cons a as=>exact halves b a (pack id as)

theorem step_ok (q : Frame) (x : Word) : (execute step (acc q) x).val=acc (advance q x) := by
  let w:=pairWord (acc q) x
  have hb : (execute before w []).val=acc q:=halves true _ _
  have he : (execute ev w []).val=x:=halves false _ _
  have hk : (execute key w []).val=q.1:=by rw [key,top,thenDo,Compose.exact_result,hb];exact halves true _ _
  have hr : (execute rest w []).val=pairWord [q.2.1] (pack id q.2.2):=by
    rw [rest,top,thenDo,Compose.exact_result,hb];exact halves false _ _
  have hf : (execute found w []).val=flag q.2.1:=by rw [found,top,thenDo,Compose.exact_result,hr];exact halves true _ _
  have hs : (execute stk w []).val=pack id q.2.2:=by rw [stk,top,thenDo,Compose.exact_result,hr];exact halves false _ _
  have ht : (execute first w []).val=q.2.2.headD []:=by
    rw [first,top,thenDo,Compose.exact_result,hs];exact stackTop _ true
  have hm : (execute more w []).val=pack id q.2.2.tail:=by
    rw [more,top,thenDo,Compose.exact_result,hs];exact stackTop _ false
  have part (b : Bool) : (execute (entry b) w []).val=b::x.tail:=by
    rw [entry,cat_ok,fixed_ok,payload,thenDo,Compose.exact_result,he,tail_ok];rfl
  have same (b : Bool) : (execute (test b) w []).val=flag (decide (q.2.2.headD []=b::x.tail)):=by
    rw [test,run_binary,ht,part,ForestEquality.exact_eq]
  have tag : (execute (thenDo ev (GraphScan.machine peek)) w []).val=flag (x.headD false):=by
    rw [thenDo,Compose.exact_result,he,head_ok];rfl
  rw [step,ForestWalkCore.fed,join_ok]
  change (execute _ w []).val=_
  rw [CompileSelect.selected _ _ _ _ _ hf]
  cases z:q.2.1 with
  | true=>simpa [advance,z] using hb
  | false=>
    rw [ite_eq_right (by decide),CompileSelect.selected _ _ _ _ _ tag]
    cases tagBit:x.headD false with
    | false=>
      simp only [Bool.false_eq_true,ite_false,tip,mk_ok,hk,hs,run_binary,he,ForestEquality.exact_eq,
        advance,z,tagBit,acc,flag]
    | true=>
      simp only [ite_true,node,put,mk_ok,hk,fixed_ok,advance,z,Bool.false_eq_true,ite_false,tagBit,acc,update]
      rw [CompileSelect.selected _ _ _ _ _ (same false)]
      by_cases a:q.2.2.headD []=false::x.tail
      · simp only [a,decide_true,ite_true,mk_ok,part,hm];rfl
      · simp only [a,decide_false,Bool.false_eq_true,ite_false]
        rw [CompileSelect.selected _ _ _ _ _ (same true)]
        by_cases b:q.2.2.headD []=true::x.tail
        · simp only [b,decide_true,ite_true,hm]
        · simp only [b,decide_false,Bool.false_eq_true,ite_false,mk_ok,part,hs];rfl

end MostLikelyDelaunay.PathScan
