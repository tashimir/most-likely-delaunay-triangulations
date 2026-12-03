-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.Bootstrap
import MostLikelyDelaunay.QueryWire

namespace MostLikelyDelaunay.QueryDigits
open WordMachine TMTable TMCall StackTape TMRegisterScan
open Stacks (Instruction Code Steps)

def header : Code 2 := fun (q,x,_,_)=>do
  let b←x
  if q=0 then some ⟨if b then 1 else 2,.pop,.keep,.keep,some b⟩
  else if q=1 then some ⟨0,.pop,.keep,.push b,none⟩ else none

private theorem headers (v x w o : Word) :
    Steps header (2*v.length+1) (frame 0 ⟨record v++x,[],w,o⟩)
      (frame 2 ⟨x,[],v.reverse++w,false::(List.replicate v.length true++o)⟩) := by
  induction v generalizing w o with
  | nil=>exact .more rfl (.done _)
  | cons b bs ih=>
    have path:=Steps.more (g:=header) (f:=frame 0 ⟨record (b::bs)++x,[],w,o⟩)
      (i:=⟨1,.pop,.keep,.keep,some true⟩) rfl (Steps.more
      (i:=⟨0,.pop,.keep,.push b,none⟩) rfl (ih (b::w) (true::o)))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.replicate_succ',Nat.mul_add,Nat.mul_one,Nat.add_assoc] using path

def flip : Code 0 := fun (_,_,_,w)=>w.map (fun b=>⟨0,.keep,.push b,.pop,none⟩)

private theorem flips (w x r o : Word) : Steps flip w.length (frame 0 ⟨x,r,w,o⟩)
    (frame 0 ⟨x,w.reverse++r,[],o⟩) := by
  induction w generalizing r with
  | nil=>exact .done _
  | cons b bs ih=>
    have path:=Steps.more (g:=flip) (f:=frame 0 ⟨x,r,b::bs,o⟩)
      (i:=⟨0,.keep,.push b,.pop,none⟩) rfl (ih (b::r))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using path

def drain : Code 0 := fun (_,_,r,_)=>r.map (fun b=>⟨0,.keep,.pop,.keep,some b⟩)

private theorem drains (r x o : Word) : Steps drain r.length (frame 0 ⟨x,r,[],o⟩)
    (frame 0 ⟨x,[],[],r.reverse++o⟩) := by
  induction r generalizing o with
  | nil=>exact .done _
  | cons b bs ih=>
    have path:=Steps.more (g:=drain) (f:=frame 0 ⟨x,b::bs,[],o⟩)
      (i:=⟨0,.keep,.pop,.keep,some b⟩) rfl (ih (b::o))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using path

def writer : Routine := seq (seq (fromStacks header) (fromStacks flip)) (fromStacks drain)
def wire (v : Word) : Word := List.replicate v.length true++false::v

theorem writes_digits (v x o : Word) : Contract writer (8*v.length+4)
    ⟨record v++x,[],[],o⟩ ⟨x,[],[],(wire v).reverse++o⟩ := by
  have a:=of_steps header _ _ (headers v x [] o) (by cases x <;> rfl)
  simp only [List.append_nil] at a
  let h:=false::(List.replicate v.length true++o)
  have b:=of_steps flip _ _ (flips v.reverse x [] h) rfl
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at b
  have c:=of_steps drain _ _ (drains v x h) rfl
  have z:=(a.seq b).seq c
  have len : 2*(2*v.length+1)+(2*v.length+1)+(2*v.length+1)=8*v.length+4 := by omega
  rw [len] at z
  simpa only [writer,wire,List.reverse_append,List.reverse_cons,List.reverse_replicate,
    List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,h] using z

def binary (n : ℕ) : Word := (List.range (n.log2+1)).map n.testBit

theorem numeral_eq (n : ℕ) : wire (binary n)=CompletionBudget.numeral n := by
  simp only [wire,binary,List.length_map,List.length_range,CompletionBudget.numeral,List.append_assoc,
    List.singleton_append]

def tagCode : Code 1 := fun (q,x,_,_)=>if q=0 then x.map (fun b=>⟨1,.pop,.keep,.keep,some b⟩) else none
def tag := fromStacks tagCode
theorem writes_tag (b : Bool) (x o : Word) : Contract tag 2 ⟨b::x,[],[],o⟩ ⟨x,[],[],b::o⟩ := by
  exact of_steps tagCode (n:=1) (i:=1) ⟨b::x,[],[],o⟩ ⟨x,[],[],b::o⟩
    (Steps.more (i:=⟨1,.pop,.keep,.keep,some b⟩) rfl (.done _)) rfl

end MostLikelyDelaunay.QueryDigits
