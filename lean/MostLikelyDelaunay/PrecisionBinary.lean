-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.PrecisionLog

namespace MostLikelyDelaunay.PrecisionBinary
open WordMachine Stacks TMTable CompileUnary
open QueryDigits (binary)

def code : Code 5 := fun (q,x,r,_) =>
  match q.val with
  | 0 => if x.isNone then some ⟨5,.keep,.keep,.keep,some false⟩ else some ⟨1,.keep,.keep,.keep,none⟩
  | 1 => x.map (fun _=>⟨2,.keep,.keep,.keep,none⟩)
  | 2 => if x.isNone then some ⟨3,.keep,.keep,.keep,some false⟩ else some ⟨4,.pop,.keep,.keep,none⟩
  | 4 => if x.isNone then some ⟨3,.keep,.keep,.keep,some true⟩ else some ⟨2,.pop,.push true,.keep,none⟩
  | 3 => if r.isNone then some ⟨1,.keep,.keep,.keep,none⟩ else some ⟨3,.push true,.pop,.keep,none⟩
  | _ => none

private def f (q : State 5) (x r : ℕ) (o : Word) : Frame 5 := ⟨q,tally x,tally r,[],o⟩

private theorem half (x r : ℕ) (o : Word) : Steps code (x+1) (f 2 x r o)
    (f 3 0 (r+x/2) (x.bodd::o)) := by
  match x with
  | 0 => exact .more rfl (.done _)
  | 1 => exact .more rfl (.more rfl (.done _))
  | x+2 =>
    have h:=Steps.more (g:=code) (f:=f 2 (x+2) r o) (i:=⟨4,.pop,.keep,.keep,none⟩) rfl
      (Steps.more (i:=⟨2,.pop,.push true,.keep,none⟩) rfl (half x (r+1) o))
    rw [show r+(x+2)/2=r+1+x/2 by omega]
    simpa only [Nat.bodd_succ,Bool.not_not] using h

private theorem restore (r x : ℕ) (o : Word) : Steps code (r+1) (f 3 x r o) (f 1 (x+r) 0 o) := by
  induction r generalizing x with
  | zero => exact .more rfl (.done _)
  | succ r ih =>
    rw [show x+(r+1)=x+1+r by omega]
    exact .more rfl (ih (x+1))

private theorem join {n m a b c} (p : Steps code n a b) (q : Steps code m b c) :
    Steps code (m+n) a c := by
  induction p with
  | done => exact q
  | more h _ ih => exact .more h (ih q)

private theorem bits_succ (n : ℕ) : (n+1).bits=(n+1).bodd::((n+1)/2).bits := by
  have ob : (n+1)/2=0 → (n+1).bodd=true := by
    intro h; have eq : n=0 := by omega
    subst n; rfl
  have h:=Nat.bits_append_bit ((n+1)/2) (n+1).bodd ob
  rw [←Nat.div2_val,Nat.bit_bodd_div2] at h
  exact h

private theorem rounds (n : ℕ) (o : Word) : ∃ t≤n*(2*n+4),Steps code t
    (f 1 n 0 o) (f 1 0 0 (n.bits.reverse++o)) := by
  induction n using Nat.strong_induction_on generalizing o with
  | h n ih =>
    cases n with
    | zero => exact ⟨0,Nat.zero_le _,.done _⟩
    | succ n =>
      let a:=n+1
      have lower : a/2<a := by dsimp [a];omega
      obtain ⟨t,ht,rest⟩:=ih (a/2) lower (a.bodd::o)
      have op:=half a 0 o
      have back:=restore (a/2) 0 (a.bodd::o)
      simp only [Nat.zero_add] at op back
      have path:= Steps.more (g:=code) (f:=f 1 a 0 o) (i:=⟨2,.keep,.keep,.keep,none⟩)
        rfl (join op (join back rest))
      refine ⟨t+(a/2+1)+(a+1)+1,?_,?_⟩
      · have hb : a/2*(2*(a/2)+4) ≤ (a-1)*(2*a+4) := by gcongr;omega
        have eq : a*(2*a+4)=(a-1)*(2*a+4)+(2*a+4) := by dsimp [a];simp only [Nat.succ_mul]
        change _≤a*(2*a+4);omega
      · rw [bits_succ n,List.reverse_cons,List.append_assoc,List.singleton_append]
        exact path

def machine := compile (control code) 5

theorem exact (n : ℕ) : (execute machine (tally n) []).val=binary n := by
  cases n with
  | zero =>
    have path := Steps.more (g:=code) (f:=initial 5 [] []) (i:=⟨5,.keep,.keep,.keep,some false⟩) rfl (.done _)
    exact execute_stack code 5 [] [] path rfl (by decide)
  | succ n =>
    obtain ⟨t,ht,path⟩:=rounds (n+1) []
    have run:=Steps.more (g:=code) (f:=initial 5 (tally (n+1)) []) (i:=⟨1,.keep,.keep,.keep,none⟩) rfl path
    apply Eq.trans (execute_stack code 5 _ _ run rfl ?_)
    · rw [NumericWire.binary_padded]
      simp only [f,List.append_nil,List.reverse_reverse]
      cases eqn : (n+1).bits with
      | nil => rw [bits_succ n] at eqn;contradiction
      | cons b bs => rfl
    · simp only [tally,List.length_replicate,List.length_nil,Nat.add_zero]
      nlinarith only [ht,Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4),Nat.zero_le (n^5)]

end MostLikelyDelaunay.PrecisionBinary
