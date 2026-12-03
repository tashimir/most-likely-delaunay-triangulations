-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CompileStructural
import MostLikelyDelaunay.ParamCutoff

namespace MostLikelyDelaunay.CompileUnary
open WordMachine Stacks TMTable
open StackTape (Op)
open FaceCost CompileStructural
open scoped ParamArithmetic

def tally (n : ℕ) : Word := List.replicate n true
def flag (v : Bool) : Word := [v]

def multiply : Stacks.Code 2 := fun (q,x,r,w) =>
  if q=0 then x.map fun _ => ⟨1,.pop,.keep,.keep,none⟩
  else if q=1 then
    match r with
    | some _ => some ⟨1,.keep,.pop,.push true,some true⟩
    | none => some ⟨2,.keep,.keep,.keep,none⟩
  else match w with
    | some _ => some ⟨2,.keep,.push true,.pop,none⟩
    | none => some ⟨0,.keep,.keep,.keep,none⟩

private def frame (q : State 2) (x r w o : ℕ) : Frame 2 :=
  ⟨q,tally x,tally r,tally w,tally o⟩

private theorem traverse (x r w o : ℕ) : Steps multiply (r+1)
    (frame 1 x r w o) (frame 2 x 0 (w+r) (o+r)) := by
  induction r generalizing w o with
  | zero => exact .more rfl (.done _)
  | succ r ih =>
    have a := Steps.more (g:=multiply) (f:=frame 1 x (r+1) w o)
      (i:=⟨1,.keep,.pop,.push true,some true⟩) rfl (ih (w+1) (o+1))
    simpa only [Nat.add_assoc,Nat.add_comm 1] using a

private theorem restore (x r w o : ℕ) : Steps multiply (w+1)
    (frame 2 x r w o) (frame 0 x (r+w) 0 o) := by
  induction w generalizing r with
  | zero => exact .more rfl (.done _)
  | succ w ih =>
    have a := Steps.more (g:=multiply) (f:=frame 2 x r (w+1) o)
      (i:=⟨2,.keep,.push true,.pop,none⟩) rfl (ih (r+1))
    simpa only [Nat.add_assoc,Nat.add_comm 1] using a

private theorem append_steps {s} {g : Stacks.Code s} {i j a b c}
    (p : Steps g i a b) (q : Steps g j b c) : Steps g (j+i) a c := by
  induction p with
  | done => exact q
  | more h _ ih => exact .more h (ih q)

private theorem product_steps (x r o : ℕ) : Steps multiply (x*(2*r+3))
    (frame 0 x r 0 o) (frame 0 0 r 0 (o+x*r)) := by
  induction x generalizing o with
  | zero => simp [Steps.done]
  | succ x ih =>
    have a := traverse x r 0 o
    have b := restore x 0 r (o+r)
    simp only [Nat.zero_add] at a b
    have rest := append_steps a (append_steps b (ih (o+r)))
    have h := Steps.more (g:=multiply) (f:=frame 0 (x+1) r 0 o)
      (i:=⟨1,.pop,.keep,.keep,none⟩) rfl rest
    convert h using 1 <;> congr 1 <;> ring

def productMachine : Machine := compile (control multiply) 3

theorem product_exact (x r : ℕ) :
    (execute productMachine (tally x) (tally r)).val = tally (x*r) := by
  have p:=product_steps x r 0
  simp only [Nat.zero_add] at p
  apply Eq.trans (execute_stack multiply 3 _ _ p rfl ?_)
  · simp [frame,tally]
  · simp only [tally,List.length_replicate]
    nlinarith only [Nat.zero_le (x^3),Nat.zero_le (r^3),Nat.zero_le (x^2*r),
      Nat.zero_le (x*r^2),Nat.zero_le (x^2),Nat.zero_le (r^2),Nat.zero_le (x*r),
      Nat.zero_le x, Nat.zero_le r]

def compare : Stacks.Code 1 := fun (q,x,r,_) =>
  if q=0 then
    match x,r with
    | none,_ => some ⟨1,.keep,.keep,.keep,some true⟩
    | some _,none => some ⟨1,.keep,.keep,.keep,some false⟩
    | some _,some _ => some ⟨0,.pop,.pop,.keep,none⟩
  else none

private theorem compare_steps (x r : ℕ) : ∃ z, Steps compare (min x r + 1)
    (initial 1 (tally x) (tally r)) z ∧ z.state=1 ∧ z.outRev=flag (decide (x≤r)) := by
  induction x generalizing r with
  | zero =>
    refine ⟨_,.more (i:=⟨1,.keep,.keep,.keep,some true⟩) rfl (.done _),rfl,?_⟩
    simp [flag,advance,initial]
  | succ x ih =>
    cases r with
    | zero =>
      refine ⟨_,.more (i:=⟨1,.keep,.keep,.keep,some false⟩) rfl (.done _),rfl,?_⟩
      simp [flag,advance,initial]
    | succ r =>
      obtain ⟨z,h,hs,he⟩ := ih r
      have p := Steps.more (g:=compare) (f:=initial 1 (tally (x+1)) (tally (r+1)))
        (i:=⟨0,.pop,.pop,.keep,none⟩) rfl h
      exact ⟨z,by simpa only [Nat.succ_min_succ] using p,hs,by simpa using he⟩

def compareMachine : Machine := compile (control compare) 1

theorem compare_exact (x r : ℕ) :
    (execute compareMachine (tally x) (tally r)).val = flag (decide (x≤r)) := by
  obtain ⟨z,h,hs,he⟩:=compare_steps x r
  apply Eq.trans (execute_stack compare 1 _ _ h ?_ ?_)
  · rw [he];rfl
  · simp [frameKey,compare,hs]
  · simp [tally];omega

end MostLikelyDelaunay.CompileUnary
