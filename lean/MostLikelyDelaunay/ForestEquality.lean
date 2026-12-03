-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CompileSelect
import MostLikelyDelaunay.CompileFirst

namespace MostLikelyDelaunay.ForestEquality
open WordMachine Stacks TMTable CompileUnary

private def cmp : Stacks.Code 1 := fun (q,x,r,_) =>
  if q=0 then
    match x,r with
    | some a,some b => if a=b then some ⟨0,.pop,.pop,.keep,none⟩
                        else some ⟨1,.keep,.keep,.keep,some false⟩
    | none,none => some ⟨1,.keep,.keep,.keep,some true⟩
    | _,_ => some ⟨1,.keep,.keep,.keep,some false⟩
  else none

private theorem steps (x r : Word) : ∃ t z, Steps cmp t (initial 1 x r) z ∧ z.state=1 ∧
    z.outRev=flag (decide (x=r)) ∧ t≤x.length+1 := by
  induction x generalizing r with
  | nil =>
    cases r with
    | nil => exact ⟨1,_,.more (i:=⟨1,.keep,.keep,.keep,some true⟩) rfl (.done _),rfl,rfl,by simp⟩
    | cons b r => exact ⟨1,_,.more (i:=⟨1,.keep,.keep,.keep,some false⟩) rfl (.done _),rfl,rfl,by simp⟩
  | cons b x ih =>
    cases r with
    | nil => exact ⟨1,_,.more (i:=⟨1,.keep,.keep,.keep,some false⟩) rfl (.done _),rfl,rfl,by simp⟩
    | cons c r =>
      by_cases bc : b=c
      · subst c
        obtain ⟨t,z,run,halt,out,time⟩:=ih r
        have same : cmp (frameKey (initial 1 (b::x) (b::r)))=some ⟨0,.pop,.pop,.keep,none⟩ := by cases b <;> rfl
        refine ⟨_,_,.more same run,halt,?_,?_⟩
        · simpa using out
        · simp;omega
      · have diff : cmp (frameKey (initial 1 (b::x) (c::r)))=some ⟨1,.keep,.keep,.keep,some false⟩ := by
          cases b <;> cases c <;> simp_all <;> rfl
        refine ⟨1,_,.more diff (.done _),rfl,?_,by simp⟩
        simp [advance,initial,flag,bc]

def machine := compile (control cmp) 2

theorem exact_eq (x r : Word) : (execute machine x r).val=flag (decide (x=r)) := by
  obtain ⟨t,z,run,halt,out,time⟩:=steps x r
  apply Eq.trans (execute_stack cmp 2 x r run ?_ ?_)
  · rw [out];rfl
  · simp [cmp,frameKey,halt]
  · nlinarith [Nat.zero_le (x.length^2),Nat.zero_le (r.length^2),Nat.zero_le (x.length*r.length)]

end MostLikelyDelaunay.ForestEquality
