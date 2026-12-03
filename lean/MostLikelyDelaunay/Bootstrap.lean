-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.TMSelect

namespace MostLikelyDelaunay.Bootstrap
open WordMachine TMTable TMCall TMRegisterScan TMSelect StackTape
open Stacks (Instruction Code Steps)

private def active (seed : Bool) (x r w o : Word) : Data :=
  if seed then ⟨r,x,w,o⟩ else ⟨x,r,w,o⟩

private def readOp (seed : Bool) (q : State 3) : Instruction 3 :=
  if seed then ⟨q,.keep,.pop,.push true,none⟩ else ⟨q,.pop,.keep,.push true,none⟩

private def put (q : State 3) (b : Bool) : Instruction 3 := ⟨q,.keep,.keep,.push b,none⟩

def encode (seed : Bool) : Code 3 := fun (q,x,r,_) =>
  if q=0 then
    match (if seed then r else x) with
    | none=>some (put 3 false)
    | some b=>some (readOp seed (if b then 2 else 1))
  else if q=1 then some (put 0 false)
  else if q=2 then some (put 0 true)
  else none

private theorem encode_steps (seed : Bool) (x r w o : Word) :
    Steps (encode seed) (2*x.length+1) (frame 0 (active seed x r w o))
      (frame 3 (active seed [] r ((record x).reverse++w) o)) := by
  induction x generalizing w with
  | nil=>apply Steps.more (i:=put 3 false);cases seed <;> rfl
         cases seed <;> exact .done _
  | cons b xs ih=>
    have path := Steps.more (g:=encode seed) (f:=frame 0 (active seed (b::xs) r w o))
      (z:=frame 3 (active seed [] r ((record xs).reverse++b::true::w) o))
      (i:=readOp seed (if b then 2 else 1)) (by cases seed <;> cases b <;> rfl)
      (Steps.more (i:=put 0 b) (by cases seed <;> cases b <;> rfl)
        (by cases seed <;> exact ih _))
    simpa only [record,List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,
      Nat.mul_add,Nat.mul_one,Nat.add_assoc] using path

private theorem encode_ok (seed : Bool) (x r w o : Word) :
    Contract (fromStacks (encode seed)) (2*(2*x.length+1)) (active seed x r w o)
      (active seed [] r ((record x).reverse++w) o) := by
  apply of_steps _ _ _ (encode_steps ..)
  cases seed <;> rfl

def pour : Code 0 := fun (_,_,_,w)=>w.map (fun b=>⟨0,.push b,.keep,.pop,none⟩)

private theorem pour_steps (w x r o : Word) : Steps pour w.length (frame 0 ⟨x,r,w,o⟩)
    (frame 0 ⟨w.reverse++x,r,[],o⟩) := by
  induction w generalizing x with
  | nil=>exact .done _
  | cons b bs ih=>
    have path:=Steps.more (g:=pour) (f:=frame 0 ⟨x,r,b::bs,o⟩)
      (i:=⟨0,.push b,.keep,.pop,none⟩) rfl (ih (b::x))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using path

private theorem pour_ok (w x r o : Word) : Contract (fromStacks pour) (2*w.length)
    ⟨x,r,w,o⟩ ⟨w.reverse++x,r,[],o⟩ := of_steps _ _ _ (pour_steps ..) rfl

def boot (extra : ℕ) : Routine :=
  seq (seq (seq (seq (fromStacks (encode false)) (fromStacks (encode true)))
       (prepend (List.replicate extra false))) (fromStacks pour)) (changeW (.push false) none)

theorem empty_bank (k : ℕ) : bank (List.replicate k ([]:Word))=List.replicate k false := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [List.replicate_succ,bank,List.flatMap_cons,record,List.singleton_append] at ih ⊢;rw [ih]

theorem record_size (x : Word) : (record x).length=2*x.length+1 := by
  induction x with
  | nil=>rfl
  | cons b bs ih=>simp only [record,List.length_cons,ih];omega

theorem boot_ok (extra : ℕ) (x r : Word) :
    ∃ n, n≤12*(x.length+r.length+extra+2) ∧
      Contract (boot extra) n ⟨x,r,[],[]⟩
        ⟨bank (x::r::List.replicate extra []),[],stateWord 0,[]⟩ := by
  let u:=(record x).reverse++([]:Word)
  let v:=(record r).reverse++u
  let w:=List.replicate extra false++v
  have a:=encode_ok false x r [] []
  have b:=encode_ok true r [] u []
  have c:=prepend_ok (List.replicate extra false) [] [] v []
  have d:=pour_ok w [] [] []
  have e:=changeW_ok (.push false) none (w.reverse++[]) [] [] []
  have h:=(((a.seq b).seq c).seq d).seq e
  refine ⟨2*(2*x.length+1)+(2*(2*r.length+1)+1)+(3*(List.replicate extra false).length+1)+(2*w.length+1)+(2+1),?_,?_⟩
  · simp only [w,v,u,List.length_append,List.length_replicate,List.length_reverse,record_size,List.length_nil]
    omega
  · have eq : w.reverse++[]=bank (x::r::List.replicate extra []) := by
      simp only [w,v,u,List.reverse_append,List.reverse_reverse,
        List.append_nil,List.reverse_replicate,List.append_assoc]
      change _=record x++(record r++bank (List.replicate extra []))
      rw [empty_bank]
    rw [←eq]
    exact h

end MostLikelyDelaunay.Bootstrap
