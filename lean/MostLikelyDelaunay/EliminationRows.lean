-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.EndpointGeometry
import MostLikelyDelaunay.PlaneEmbeddingXor

namespace MostLikelyDelaunay.EliminationRows
open WordMachine Stacks TMTable PlaneEmbeddingXor
open StackTape

def wire : (n : ℕ) → Row n → Word
  | 0,b=>[b]
  | n+1,r=>r.1::wire n r.2

def vars : (n : ℕ) → Row n → Word
  | 0,_=>[]
  | n+1,x=>x.1::vars n x.2

@[simp] theorem wire_length (n : ℕ) (r : Row n) : (wire n r).length=n+1 := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg (·+1) (ih r.2)

@[simp] theorem vars_length (n : ℕ) (r : Row n) : (vars n r).length=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg (·+1) (ih r.2)

def eliminate : Code 2 := fun (q,x,r,_)=>do
  let a ← x
  if q=0 then return ⟨if a then 2 else 1,.pop,.keep,.keep,none⟩
  if q=1 then return ⟨1,.pop,.keep,.keep,some a⟩
  let b ← r
  return ⟨2,.pop,.pop,.keep,some (xor b a)⟩

private def f {s} (q : State s) (x r o : Word) : Frame s := ⟨q,x,r,[],o⟩

private theorem copy (w p o : Word) : Steps eliminate w.length (f 1 w p o)
    (f 1 [] p (w.reverse++o)) := by
  induction w generalizing o with
  | nil=>exact .done _
  | cons a w ih=>simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using
      (Steps.more (g:=eliminate) (i:=⟨1,.pop,.keep,.keep,some a⟩) (f:=f 1 (a::w) p o) rfl (ih (a::o)))

private theorem add (n : ℕ) (p r : Row n) (o : Word) : Steps eliminate (n+1)
    (f 2 (wire n r) (wire n p) o) (f 2 [] [] ((wire n (plus n p r)).reverse++o)) := by
  induction n generalizing o with
  | zero=>exact .more rfl (.done _)
  | succ n ih=>
    simpa only [wire,plus,List.reverse_cons,List.append_assoc,List.singleton_append] using
      (Steps.more (g:=eliminate) (f:=f 2 (wire (n+1) r) (wire (n+1) p) o)
       (i:=⟨2,.pop,.pop,.keep,some (xor p.1 r.1)⟩) rfl (ih p.2 r.2 (xor p.1 r.1::o)))

def clearMachine := compile (control eliminate) 2

theorem exact_clear (n : ℕ) (p : Row n) (r : Row (n+1)) :
    (execute clearMachine (wire (n+1) r) (wire n p)).val=wire n (clear n p r) := by
  obtain ⟨b,z⟩:=r
  have lengthBound : 2*(n+2)≤((wire (n+1) (b,z)).length+(wire n p).length+2)^2 := by
    rw [wire_length (n+1) (b,z),wire_length n p];nlinarith [Nat.zero_le (n^2)]
  cases b with
  | false=>
    have path:=Steps.more (g:=eliminate) (f:=initial 2 (wire (n+1) (false,z)) (wire n p))
      (i:=⟨1,.pop,.keep,.keep,none⟩) rfl (copy (wire n z) (wire n p) [])
    rw [wire_length] at path
    simpa [clearMachine,clear,f] using execute_stack eliminate 2 _ _ path rfl lengthBound
  | true=>
    have path:=Steps.more (g:=eliminate) (f:=initial 2 (wire (n+1) (true,z)) (wire n p))
      (i:=⟨2,.pop,.keep,.keep,none⟩) rfl (add n p z [])
    simpa [clearMachine,clear,f] using execute_stack eliminate 2 _ _ path rfl lengthBound

private def parity (b : Bool) : State 1 := if b then 1 else 0

def substitute : Code 1 := fun (q,x,r,_)=>do
  let a ← x
  let b := decide (q=1)
  match r with
  | some u=>return ⟨parity (xor b (a && u)),.pop,.pop,.keep,none⟩
  | none=>return ⟨0,.pop,.keep,.keep,some (xor b a)⟩

private theorem dot (n : ℕ) (p x : Row n) (b : Bool) (o : Word) : Steps substitute (n+1)
    (f (parity b) (wire n p) (vars n x) o) (f 0 [] [] (xor b (eval n p x)::o)) := by
  induction n generalizing b with
  | zero=>
    apply Steps.more (i:=⟨0,.pop,.keep,.keep,some (xor b p)⟩)
    · cases b <;> rfl
    · exact .done _
  | succ n ih=>
    apply Steps.more (i:=⟨parity (xor b (p.1 && x.1)),.pop,.pop,.keep,none⟩)
    · cases b <;> rfl
    · change Steps substitute (n+1) (f (parity (xor b (p.1 && x.1))) (wire n p.2) (vars n x.2) o) _
      rw [eval,←Bool.xor_assoc]
      exact ih p.2 x.2 _

def evalMachine := compile (control substitute) 2

theorem exact_eval (n : ℕ) (p x : Row n) :
    (execute evalMachine (wire n p) (vars n x)).val=[eval n p x] := by
  have run:=dot n p x false []
  have clk : 2*(n+1)≤((wire n p).length+(vars n x).length+2)^2 := by
    rw [wire_length,vars_length];nlinarith [Nat.zero_le (n^2)]
  simpa [evalMachine,f] using execute_stack substitute 2 _ _ run rfl clk

end MostLikelyDelaunay.EliminationRows
