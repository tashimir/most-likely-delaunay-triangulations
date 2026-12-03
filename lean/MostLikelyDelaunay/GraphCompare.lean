-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Stacks
import MostLikelyDelaunay.Words

namespace MostLikelyDelaunay.GraphCompare
open WordMachine TMTable Stacks StackTape

def value (w : Word) : ℕ := w.foldr Nat.bit 0

private def prefer (p : Bool) (a b : ℕ) := decide (a<b ∨ a=b ∧ p=true)
private def update (p a b : Bool) : Bool := if a==b then p else b

private theorem bit_rule (p a b : Bool) (u v : ℕ) :
    prefer (update p a b) u v=prefer p (Nat.bit a u) (Nat.bit b v) := by
  apply Bool.eq_iff_iff.mpr
  cases p <;> cases a <;> cases b <;> simp [prefer,update,Nat.bit] <;> omega

private def st (p : Bool) : State 2 := if p then 0 else 1
private def next (p a b : Bool) : Instruction 2 := ⟨st (update p a b),.pop,.pop,.keep,none⟩
private def finish (p : Bool) : Instruction 2 := ⟨2,.keep,.keep,.keep,some p⟩

def code : Code 2 := fun (q,x,r,_) =>
  if q.val=2 then none else
  let p:=decide (q.val=0)
  some (if x.isNone && r.isNone then finish p else next p (x.getD false) (r.getD false))

private def f (p : Bool) (x r : Word) : Frame 2 := ⟨st p,x,r,[],[]⟩
private def answer (p : Bool) : Frame 2 := ⟨2,[],[],[],[p]⟩

private theorem trace (x r : Word) (p : Bool) :
    ∃ n,n≤x.length+r.length+1 ∧
      Steps code n (f p x r) (answer (prefer p (value x) (value r))) := by
  cases x with
  | nil=>
    cases r with
    | nil=>cases p <;> exact ⟨1,by decide,.more rfl (.done _)⟩
    | cons b bs=>
      obtain ⟨n,hn,run⟩:=trace [] bs (update p false b)
      change Steps code n _ (answer (prefer (update p false b) 0 (value bs))) at run
      rw [bit_rule] at run
      have h : code (frameKey (f p [] (b::bs)))=some (next p false b) := by cases p <;> rfl
      exact ⟨n+1,by simp_all only [List.length_nil,List.length_cons];omega,.more h run⟩
  | cons a as' =>
    cases r with
    | nil=>
      obtain ⟨n,hn,run⟩:=trace as' [] (update p a false)
      change Steps code n _ (answer (prefer (update p a false) (value as') 0)) at run
      rw [bit_rule] at run
      have h : code (frameKey (f p (a::as') []))=some (next p a false) := by cases p <;> rfl
      exact ⟨n+1,by simp_all only [List.length_nil,List.length_cons];omega,.more h run⟩
    | cons b bs=>
      obtain ⟨n,hn,run⟩:=trace as' bs (update p a b)
      rw [bit_rule] at run
      have h : code (frameKey (f p (a::as') (b::bs)))=some (next p a b) := by cases p <;> rfl
      exact ⟨n+1,by simp only [List.length_cons];omega,.more h run⟩
termination_by x.length+r.length
decreasing_by all_goals simp_wf <;> omega

def machine := compile (control code) 2

theorem execute_comparison (x r : Word) :
    (execute machine x r).val=[decide (value x≤value r)] := by
  obtain ⟨n,hn,run⟩:=trace x r true
  have budget : 2*n≤(x.length+r.length+2)^2 := by nlinarith
  have endRun:=execute_stack code 2 x r run (by rfl) budget
  change (execute machine x r).val=[prefer true (value x) (value r)] at endRun
  rw [endRun]
  simp [prefer,le_iff_lt_or_eq]

theorem execute_threshold (k v : ℕ) :
    (execute machine k.bits v.bits).val=[decide (k≤v)] := by
  have read (n:ℕ) : value n.bits=n := by
    induction n using Nat.binaryRec' with
    | zero=>rfl
    | bit b n nz ih=>simp [Nat.bits_append_bit n b nz,value] at *;rw [ih]
  rw [execute_comparison,read,read]

end MostLikelyDelaunay.GraphCompare
