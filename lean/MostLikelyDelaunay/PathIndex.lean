-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ParityPaths
import MostLikelyDelaunay.PrecisionWords

namespace MostLikelyDelaunay.PathIndex
open WordMachine Stacks TMTable CompileUnary
open ParityPaths (index)

private def code : Code 1 := fun (q,x,r,_)=>x.map fun _=>
  if q=0 then if r.isSome then ⟨0,.pop,.pop,.keep,some false⟩ else ⟨1,.pop,.keep,.keep,some true⟩
  else ⟨1,.pop,.keep,.keep,some false⟩

private def f (s : State 1) (x i : ℕ) (o : Word) : Frame 1 :=⟨s,tally x,tally i,[],o⟩

private theorem rest (n : ℕ) (o : Word) : Steps code n (f 1 n 0 o) (f 1 0 0 (List.replicate n false++o)) := by
  induction n generalizing o with
  | zero=>exact .done _
  | succ n ih=>
    have h:=Steps.more (g:=code) (f:=f 1 (n+1) 0 o) (i:=⟨1,.pop,.keep,.keep,some false⟩) rfl (ih (false::o))
    simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using h

private theorem run (n : ℕ) (v : Fin n) (o : Word) :
    Steps code n (f 0 n v.val o) (f 1 0 0 ((index n v).reverse++o)) := by
  induction n generalizing o with
  | zero=>exact v.elim0
  | succ n ih=>
    cases v using Fin.cases with
    | zero=>
      have h:=Steps.more (g:=code) (f:=f 0 (n+1) 0 o) (i:=⟨1,.pop,.keep,.keep,some true⟩) rfl (rest n (true::o))
      simpa only [index,Fin.val_zero,Fin.cases_zero,List.reverse_cons,List.reverse_replicate,List.append_assoc,List.singleton_append] using h
    | succ v=>
      have h:=Steps.more (g:=code) (f:=f 0 (n+1) (v.val+1) o)
        (i:=⟨0,.pop,.pop,.keep,some false⟩) rfl (ih v (false::o))
      simpa only [index,Fin.val_succ,Fin.cases_succ,List.reverse_cons,List.append_assoc,List.singleton_append] using h

def machine := compile (control code) 2

theorem onehot (n : ℕ) (v : Fin n) : (execute machine (tally n) (tally v.val)).val=index n v := by
  have h:=execute_stack code 2 (tally n) (tally v.val) (run n v []) rfl
    (by simp only [tally,List.length_replicate];nlinarith [Nat.zero_le (n^2),Nat.zero_le (v.val^2),Nat.zero_le (n*v.val)])
  simpa [machine,f] using h

def zeroPass : GraphScan.Pass 0 where
  move _ _:=(0,some false)
  finish _:=none

theorem zeros (n : ℕ) : (execute (GraphScan.machine zeroPass) (tally n) []).val=List.replicate n false := by
  rw [GraphScan.execute_scan]
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg (false::·) ih

end MostLikelyDelaunay.PathIndex
