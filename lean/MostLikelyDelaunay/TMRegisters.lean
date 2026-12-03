-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.TMRegisterScan

namespace MostLikelyDelaunay.TMRegisters
open WordMachine StackTape TMTable TMCall TMRegisterScan
open Stacks (Code Instruction Steps)

inductive Command where
  | push (b : Bool) | pop | inspect

def updated : Command → Word → Word
  | .push b,v=>b::v
  | .pop,v=>v.tail
  | .inspect,v=>v

def observed : Command → Word → Word → Word
  | .inspect,[],w=>false::w
  | .inspect,b::_,w=>true::b::w
  | _,_,w=>w

def inst (q : State 3) (x w : Op) : Instruction 3 := ⟨q,x,.keep,w,none⟩

def front (op : Command) : Code 3 := fun (q,x,_,_)=>
  if q=0 then
    match op with
    | .push b=>some (inst 1 (.push b) .keep)
    | .pop=>match x with
      | some true=>some (inst 1 .pop .keep)
      | some false=>some (inst 3 .keep .keep)
      | none=>none
    | .inspect=>match x with
      | some true=>some (inst 1 .pop .keep)
      | some false=>some (inst 3 .keep (.push false))
      | none=>none
  else if q=1 then
    match op with
    | .push _=>some (inst 3 (.push true) .keep)
    | .pop=>some (inst 3 .pop .keep)
    | .inspect=>x.map (fun b=>inst 2 (.push true) (.push b))
  else if q=2 then some (inst 3 .keep (.push true))
  else none

private def steps : Command→Word→ℕ
  | .push _,_=>2
  | .pop,[] | .inspect,[]=>1
  | .pop,_::_=>2
  | .inspect,_::_=>3

private theorem front_steps (op : Command) (v x r w o : Word) :
    Steps (front op) (steps op v) (frame 0 ⟨record v++x,r,w,o⟩)
      (frame 3 ⟨record (updated op v)++x,r,observed op v w,o⟩) := by
  cases op with
  | push b=>
    exact .more (i:=inst 1 (.push b) .keep) rfl (.more (i:=inst 3 (.push true) .keep) rfl (.done _))
  | pop=>
    cases v with
    | nil=>exact .more (i:=inst 3 .keep .keep) rfl (.done _)
    | cons b bs=>exact .more (i:=inst 1 .pop .keep) rfl (.more (i:=inst 3 .pop .keep) rfl (.done _))
  | inspect=>
    cases v with
    | nil=>exact .more (i:=inst 3 .keep (.push false)) rfl (.done _)
    | cons b bs=>
      exact .more (i:=inst 1 .pop .keep) rfl (.more (i:=inst 2 (.push true) (.push b)) rfl
        (.more (i:=inst 3 .keep (.push true)) rfl (.done _)))

theorem front_ok (op : Command) (v x r w o : Word) : Contract (fromStacks (front op)) (2*steps op v)
    ⟨record v++x,r,w,o⟩ ⟨record (updated op v)++x,r,observed op v w,o⟩ :=
  of_steps _ _ _ (front_steps op v x r w o) rfl

def access (j : ℕ) (op : Command) : Routine :=
  seq (focus j) (seq (fromStacks (front op)) (fromStacks restore))

theorem access_ok (op : Command) (before after : List Word) (v w o : Word) :
    ∃ n≤4*(bank before).length+before.length+8,Contract (access before.length op) n
      ⟨bank (before++v::after),[],w,o⟩ ⟨bank (before++updated op v::after),[],observed op v w,o⟩ := by
  let pre:=bank before
  let suffix:=bank after
  have f:=focus_ok before (record v++suffix) [] w o
  have a:=front_ok op v suffix pre.reverse w o
  have b:=restore_ok pre.reverse (record (updated op v)++suffix) (observed op v w) o
  simp only [List.append_nil] at f
  have z:=f.seq (a.seq b)
  refine ⟨2*(bank before).length+before.length+(2*steps op v+(2*pre.reverse.length+1)+1),?_,?_⟩
  · have : steps op v≤3 := by cases op <;> cases v <;> simp [steps]
    dsimp only [pre] at *
    simp only [List.length_reverse]
    omega
  · simpa only [access,bank,List.flatMap_append,List.flatMap_cons,List.reverse_reverse,pre,suffix] using z

theorem record_length (v : Word) : (record v).length=2*v.length+1 := by
  induction v with
  | nil=>rfl
  | cons b bs ih=>
    change (record bs).length+1+1=2*(bs.length+1)+1
    omega

theorem bank_length (vs : List Word) :
    (bank vs).length=2*(vs.map List.length).sum+vs.length := by
  induction vs with
  | nil=>rfl
  | cons v vs ih=>
    change (record v++bank vs).length=_
    rw [List.length_append,record_length,ih]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

end MostLikelyDelaunay.TMRegisters
