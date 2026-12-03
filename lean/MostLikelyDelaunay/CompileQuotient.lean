-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CompileUnary

namespace MostLikelyDelaunay.CompileQuotient
open WordMachine Stacks TMTable
open CompileUnary (tally)

def chunks (u : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,a => if a=0 then 0 else chunks u n (a-u)+1

theorem chunks_le (u : ℕ) (hu : 0<u) (n a : ℕ) (ha : a≤n) (j : ℕ) :
    chunks u n a ≤ j ↔ a≤u*j := by
  induction n generalizing a j with
  | zero => have := Nat.eq_zero_of_le_zero ha; subst a; simp [chunks]
  | succ n ih =>
    by_cases empty : a=0
    · simp [chunks,empty]
    · have rem : a-u≤n := by omega
      cases j with
      | zero => simp [chunks,empty]
      | succ j =>
        rw [chunks,ite_eq_right empty,Nat.succ_le_succ_iff,ih _ rem,Nat.mul_succ]
        omega

def quotient : Stacks.Code 2 := fun (q,x,r,w) =>
  if q=0 then x.map fun _ => ⟨1,.keep,.keep,.keep,some true⟩
  else if q=1 then
    if x.isSome && r.isSome then some ⟨1,.pop,.pop,.push true,none⟩
    else some ⟨2,.keep,.keep,.keep,none⟩
  else if w.isSome then some ⟨2,.keep,.push true,.pop,none⟩
    else some ⟨0,.keep,.keep,.keep,none⟩

private def f (q : State 2) (x r w o : ℕ) : Frame 2 := ⟨q,tally x,tally r,tally w,tally o⟩

private theorem take (x r w o : ℕ) : Steps quotient (min x r+1) (f 1 x r w o)
    (f 2 (x-r) (r-x) (w+min x r) o) := by
  induction x generalizing r w with
  | zero => simpa [advance,f,StackTape.Op.apply] using (Steps.more (g:=quotient) (f:=f 1 0 r w o)
      (i:=⟨2,.keep,.keep,.keep,none⟩) rfl (.done _))
  | succ x ih =>
    cases r with
    | zero => simpa [advance,f,StackTape.Op.apply] using (Steps.more (g:=quotient) (f:=f 1 (x+1) 0 w o)
        (i:=⟨2,.keep,.keep,.keep,none⟩) rfl (.done _))
    | succ r =>
      have one := Steps.more (g:=quotient) (f:=f 1 (x+1) (r+1) w o)
        (i:=⟨1,.pop,.pop,.push true,none⟩) rfl (ih r (w+1))
      simpa only [Nat.succ_min_succ,Nat.add_assoc,Nat.add_comm 1,Nat.succ_sub_succ_eq_sub] using one

private theorem restore (x r w o : ℕ) : Steps quotient (w+1)
    (f 2 x r w o) (f 0 x (r+w) 0 o) := by
  induction w generalizing r with
  | zero => exact .more rfl (.done _)
  | succ w ih =>
    have a := Steps.more (g:=quotient) (f:=f 2 x r (w+1) o)
      (i:=⟨2,.keep,.push true,.pop,none⟩) rfl (ih (r+1))
    simpa only [Nat.add_assoc,Nat.add_comm 1] using a

private theorem join {s} {g : Code s} {i j a b c}
    (p : Steps g i a b) (q : Steps g j b c) : Steps g (j+i) a c := by
  induction p with
  | done => exact q
  | more h _ ih => exact .more h (ih q)

private theorem complete (u : ℕ) (hu : 0<u) (n a o : ℕ) (ha : a≤n) :
    ∃ i≤n*(2*u+3),Steps quotient i (f 0 a u 0 o) (f 0 0 u 0 (o+chunks u n a)) := by
  induction n generalizing a o with
  | zero =>
    have eq:=Nat.eq_zero_of_le_zero ha
    subst a
    exact ⟨0,by simp,.done _⟩
  | succ n ih =>
    cases a with
    | zero => exact ⟨0,Nat.zero_le _,by simp [chunks,Steps.done]⟩
    | succ a =>
      let d:=min (a+1) u
      have cut := take (a+1) u 0 (o+1)
      simp only [Nat.zero_add] at cut
      have back := restore (a+1-u) (u-(a+1)) d (o+1)
      rw [show u-(a+1)+d = u by dsimp [d];omega] at back
      obtain ⟨j,hj,rest⟩ := ih (a+1-u) (o+1) (by omega)
      have h := Steps.more (g:=quotient) (f:=f 0 (a+1) u 0 o)
        (i:=⟨1,.keep,.keep,.keep,some true⟩) rfl (join cut (join back rest))
      refine ⟨j+(d+1)+(d+1)+1,?_,?_⟩
      · exact (show j+(d+1)+(d+1)+1≤(n+1)*(2*u+3) by rw [Nat.succ_mul]; dsimp [d];omega)
      · have e : chunks u (n+1) (a+1)=chunks u n (a+1-u)+1 := by rw [chunks,ite_eq_right (Nat.succ_ne_zero _)]
        rw [e,show o+(chunks u n (a+1-u)+1)=o+1+chunks u n (a+1-u) by omega]
        exact h

def machine : Machine := compile (control quotient) 3

theorem exact (a u : ℕ) (hu : 0<u) :
    (execute machine (tally a) (tally u)).val=tally (chunks u a a) := by
  obtain ⟨i,hi,p⟩ := complete u hu a a 0 le_rfl
  simp only [Nat.zero_add] at p
  apply Eq.trans (execute_stack quotient 3 _ _ p rfl ?_)
  · simp [f,tally]
  · simp only [tally,List.length_replicate]
    nlinarith only [hi,Nat.zero_le (a^3),Nat.zero_le (u^3),Nat.zero_le (a^2*u),
      Nat.zero_le (a*u^2),Nat.zero_le (a^2),Nat.zero_le (u^2),Nat.zero_le (a*u),
      Nat.zero_le a,Nat.zero_le u]

end MostLikelyDelaunay.CompileQuotient
