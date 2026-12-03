-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RotationModel
import MostLikelyDelaunay.PathScan

namespace MostLikelyDelaunay.RotationScan
open RotationModel WordMachine BuildCircuit CompilePair CompileLists
open Fold PrecisionWords
open ForestFromEdges (vertex)
open CompileUnary (tally)
open TMRegisterScan (record)
open GraphScan (Pass scan prepend)
open EmptyMachine (fixed fixed_ok)
open PathScan (peek shift head_ok tail_ok)

private def boundary (b : Bool) : Fin 12 := if b then 1 else 0
private def body (next emit : Bool) : Fin 12 :=
  if next then (if emit then 7 else 6) else (if emit then 5 else 4)

private def pass : Pass 11 where
  move q b:=match q.val with
    | 0=>(2,none)
    | 1=>(3,none)
    | 2=>(body b false,none)
    | 3=>(body b true,none)
    | 4=>((if b then 8 else 0),none)
    | 5=>((if b then 9 else 0),some b)
    | 6=>((if b then 10 else 1),none)
    | 7=>((if b then 11 else 1),some b)
    | 8=>(4,none)
    | 9=>(5,some b)
    | 10=>(6,none)
    | _=>(7,some b)
  finish _:=none

private theorem payload (next emit : Bool) (w tail : Word) :
    scan pass (body next emit) (record w++tail)=
    (if emit then record w else [])++scan pass (boundary next) tail := by
  induction w with
  | nil=>cases next <;> cases emit <;> rfl
  | cons b bs ih=>cases next <;> cases emit <;> cases b <;>
      simp only [record,List.cons_append,scan,body,pass,prepend,Option.elim,
        Bool.false_eq_true,ite_false,ite_true] at ih ⊢ <;> simp_all

private theorem item (next emit : Bool) (w tail : Word) :
    scan pass (boundary emit) (record (next::w)++tail)=
    (if emit then record w else [])++scan pass (boundary next) tail := by
  cases emit <;> exact payload next _ w tail

def mark (q : Fin n) (t : Event n) := decide (t=.inr q)::tally (peerOf t)

private theorem run (q : Fin n) (p : ℕ) (xs : List (Event n)) (emit : Bool) :
    scan pass (boundary emit) (pack (mark q) xs++record (false::tally p))=
      pack tally ((if emit then [firstPeer p xs] else [])++near q p xs) := by
  induction xs generalizing emit with
  | nil=>
    rw [show pack (mark q) []=[] from rfl,List.nil_append,←List.append_nil (record (false::tally p)),item]
    cases emit <;> simp [near,pack,boundary,scan,pass,prepend]
  | cons x xs ih=>
    change scan pass (boundary emit) ((record _++pack (mark q) xs)++record _) = _
    rw [List.append_assoc]
    unfold mark at *
    rw [item,ih]
    by_cases h:x=.inr q <;> cases emit <;> simp [near,h,pack,first_cons]

def peerM := CompileSelect.choose (GraphScan.machine peek) (GraphScan.machine shift)
  (thenDo (GraphScan.machine shift) (side false))

theorem peer_ok (t : Event n) : (execute peerM (token t) []).val=tally (peerOf t) := by
  cases t with
  | inr v=>
    have h : (execute (GraphScan.machine peek) (token (.inr v)) []).val=[true] := (head_ok _)
    rw [peerM,CompileSelect.selected _ _ _ _ true h,ite_eq_left rfl,tail_ok];rfl
  | inl e=>
    have h : (execute (GraphScan.machine peek) (token (.inl e)) []).val=[false] := (head_ok _)
    rw [peerM,CompileSelect.selected _ _ _ _ false h,ite_eq_right (by decide),thenDo,Compose.exact_result,tail_ok]
    exact halves false _ _

private def key := cat (fixed [true]) (side true)
private def test := call key (side false) ForestEquality.machine
private def tagged := cat test (thenDo (side false) peerM)

theorem tagged_ok (q : Fin n) (t : Event n) :
    (execute tagged (pairWord (vertex q) (token t)) []).val=mark q t := by
  simp only [tagged,cat_ok,test,invoke,key,fixed_ok,halves,Bool.false_eq_true,ite_false,
    ite_true,ForestEquality.exact_eq,thenDo,Compose.exact_result,peer_ok]
  cases t with
  | inl e=>rfl
  | inr v=>
    have same : (true::vertex q=token (.inr v)) ↔ v=q := by
      change true::vertex q=true::vertex v ↔ _
      simp only [List.cons.injEq,true_and,(ForestFromEdges.vertex_injective n).eq_iff]
      exact eq_comm
    simp [mark,peerOf,token,VertexContour.node,CompileUnary.flag] at same ⊢
    simp only [same]

def machine := thenDo (cat
  (thenDo (mk (side true) (thenDo (side false) (side true))) (MapEnv.machine tagged))
  (recWord (cat (fixed [false]) (thenDo (side false) (side false)))))
  (GraphScan.machine pass)

theorem successors (q : Fin n) (p : ℕ) (xs : List (Event n)) :
    (execute machine (pairWord (vertex q) (pairWord (pack token xs) (tally p))) []).val=pack tally (near q p xs) := by
  simp only [machine,thenDo,Compose.exact_result,cat_ok,mk_ok,halves,Bool.false_eq_true,ite_false,ite_true,
    rec_ok,fixed_ok]
  rw [MapEnv.exact_map vertex token id mark tagged tagged_ok q xs,GraphScan.execute_scan]
  change scan pass (boundary false) (pack id (xs.map (mark q))++record (false::tally p))=_
  rw [show pack id (xs.map (mark q))=pack (mark q) xs by simp [pack,List.flatMap_map,Function.comp_def]]
  exact run q p xs false

end MostLikelyDelaunay.RotationScan
