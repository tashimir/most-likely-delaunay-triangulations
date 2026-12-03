-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CompileCutoff
import MostLikelyDelaunay.CompileQuotient

namespace MostLikelyDelaunay.CompileFirst
open WordMachine TMTable CompileStructural
open CompileUnary CompileCutoff
open scoped ParamArithmetic

private def maxOp : Stacks.Code 0 := fun (_,x,r,_) =>
  if x.isSome || r.isSome then some ⟨0,.pop,.pop,.keep,some true⟩ else none

private def frame (u v o : ℕ) : Stacks.Frame 0 := ⟨0,tally u,tally v,[],tally o⟩

private theorem max_steps (u v o : ℕ) : Stacks.Steps maxOp (max u v) (frame u v o)
    (frame 0 0 (o+max u v)) := by
  induction u generalizing v o with
  | zero =>
    induction v generalizing o with
    | zero => exact .done _
    | succ v ih =>
      have h := Stacks.Steps.more (g:=maxOp) (f:=frame 0 (v+1) o)
        (i:=⟨0,.pop,.pop,.keep,some true⟩) rfl (ih (o+1))
      simpa only [Nat.zero_max,Nat.add_assoc,Nat.add_comm 1] using h
  | succ u ih =>
    cases v with
    | zero =>
      have h := Stacks.Steps.more (g:=maxOp) (f:=frame (u+1) 0 o)
        (i:=⟨0,.pop,.pop,.keep,some true⟩) rfl (ih 0 (o+1))
      simpa only [Nat.max_zero,Nat.add_assoc,Nat.add_comm 1] using h
    | succ v =>
      have h := Stacks.Steps.more (g:=maxOp) (f:=frame (u+1) (v+1) o)
        (i:=⟨0,.pop,.pop,.keep,some true⟩) rfl (ih v (o+1))
      simpa only [Nat.succ_max_succ,Nat.add_assoc,Nat.add_comm 1] using h

def maxMachine := compile (Stacks.control maxOp) 2

theorem max_ok (a b : ℕ) : (execute maxMachine (tally a) (tally b)).val=tally (max a b) := by
  have p:=max_steps a b 0
  rw [Nat.zero_add] at p
  apply Eq.trans (Stacks.execute_stack maxOp 2 _ _ p rfl ?_)
  · simp [frame,tally]
  · simp only [tally,List.length_replicate]
    have bound : max a b ≤ a+b := by omega
    nlinarith only [bound, Nat.zero_le ((a+b)^2),Nat.zero_le a,Nat.zero_le b]

def binary (p q op : Machine) := KeepLeft.machine q (Compose.machine p op)

theorem run_binary (p q op : Machine) (x : Word) :
    (execute (binary p q op) x []).val =
    (execute op (execute p x []).val (execute q x []).val).val := by
  rw [binary,KeepLeft.exact_result,Compose.exact_result]

def machine (lo A q : ℕ) :=
  let numerator := (lhs A q).machine
  let denominator := (power (first tally tally) q).machine
  binary (EmptyMachine.fixed (tally lo))
    (binary numerator denominator CompileQuotient.machine) maxMachine

theorem exact (lo A q u v : ℕ) (hu : 0<u) :
    (execute (machine lo A q) (fraction (u,v)) []).val =
      tally ((ParamCutoff.code lo A 1 q).val (u,v)) := by
  let a := (A*v)^q
  let d := u^q
  have hd : 0<d := pow_pos hu q
  have num : (execute (lhs A q).machine (fraction (u,v)) []).val=tally a := by
    rw [(lhs A q).correct]
    rw [ParamArithmetic.powN_val];rfl
  have den : (execute (power (first tally tally) q).machine (fraction (u,v)) []).val=tally d := by
    rw [fraction,(power (first tally tally) q).correct]
    rw [ParamArithmetic.powN_val];rfl
  have key := ParamCutoff.computes lo A 1 q u v (max lo (CompileQuotient.chunks d a a))
    (by decide) hu (fun j => by
      rw [max_le_iff,CompileQuotient.chunks_le d hd a a le_rfl j,pow_one])
  rw [machine,run_binary,EmptyMachine.fixed_ok,run_binary,num,den,CompileQuotient.exact _ _ hd,
    max_ok,key]

end MostLikelyDelaunay.CompileFirst
