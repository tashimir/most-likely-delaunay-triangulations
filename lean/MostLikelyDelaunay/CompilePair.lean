-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.TMRegisterScan
import MostLikelyDelaunay.GraphScan

namespace MostLikelyDelaunay.CompilePair
open WordMachine TMTable Stacks
open TMRegisterScan (record)

def pairWord (x y : Word) : Word := record x ++ y

def emitPair : Code 2 := fun (q,x,r,_) =>
  if q = 0 then
    match x with
    | none => some ⟨2,.keep,.keep,.keep,some false⟩
    | some _ => some ⟨1,.keep,.keep,.keep,some true⟩
  else if q = 1 then x.map fun b => ⟨0,.pop,.keep,.keep,some b⟩
  else r.map fun b => ⟨2,.keep,.pop,.keep,some b⟩

private theorem suffix_steps (r o : Word) : Steps emitPair r.length
    ⟨2,[],r,[],o⟩ ⟨2,[],[],[],r.reverse ++ o⟩ := by
  induction r generalizing o with
  | nil => exact .done _
  | cons b bs ih =>
    have h := Steps.more (g:=emitPair) (f:=⟨2,[],b::bs,[],o⟩)
      (i:=⟨2,.keep,.pop,.keep,some b⟩) rfl (ih (b::o))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using h

private theorem pair_steps (x r o : Word) : Steps emitPair (2*x.length+1+r.length)
    ⟨0,x,r,[],o⟩ ⟨2,[],[],[],(pairWord x r).reverse ++ o⟩ := by
  induction x generalizing o with
  | nil =>
    have h := Steps.more (g:=emitPair) (f:=⟨0,[],r,[],o⟩)
      (i:=⟨2,.keep,.keep,.keep,some false⟩) rfl (suffix_steps r (false::o))
    simpa [pairWord, record, Nat.add_comm 1, List.append_assoc] using h
  | cons b bs ih =>
    have h := Steps.more (g:=emitPair) (f:=⟨0,b::bs,r,[],o⟩)
      (i:=⟨1,.keep,.keep,.keep,some true⟩) rfl (Steps.more
      (i:=⟨0,.pop,.keep,.keep,some b⟩) rfl (ih (b::true::o)))
    convert h using 1 <;> simp [pairWord,record,List.append_assoc]
    omega

def join : Machine := compile (control emitPair) 2

theorem join_ok (x r : Word) : (execute join x r).val = pairWord x r := by
  apply Eq.trans (execute_stack emitPair 2 x r (pair_steps x r []) rfl ?_)
  · simp
  · nlinarith [Nat.zero_le ((x.length+r.length)^2)]

def project (left : Bool) : GraphScan.Pass 2 where
  move q b :=
    if q = 0 then (if b then 1 else 2, none)
    else if q = 1 then (0, if left then some b else none)
    else (2, if left then none else some b)
  finish _ := none

private theorem project_suffix (left : Bool) (y : Word) :
    GraphScan.scan (project left) 2 y = if left then [] else y := by
  induction y with
  | nil => cases left <;> rfl
  | cons b bs ih =>
    cases left <;> simp_all [GraphScan.scan, GraphScan.prepend, project]

theorem project_ok (left : Bool) (x y : Word) :
    (execute (GraphScan.machine (project left)) (pairWord x y) []).val =
    if left then x else y := by
  rw [GraphScan.execute_scan]
  induction x with
  | nil => exact project_suffix left y
  | cons b bs ih =>
    cases left <;> simpa [pairWord, record, GraphScan.scan, GraphScan.prepend,
      project] using ih

end MostLikelyDelaunay.CompilePair
