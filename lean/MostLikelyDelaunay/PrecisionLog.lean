-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CompileUnary
import MostLikelyDelaunay.NumericWire

namespace MostLikelyDelaunay.PrecisionLog
open WordMachine Stacks TMTable
open CompileUnary (tally)

def code : Stacks.Code 4 := fun (q,x,r,_) =>
  match q.val with
  | 0 => x.map (fun _ => ⟨1,.pop,.keep,.keep,none⟩)
  | 1 => x.map (fun _ => ⟨2,.keep,.keep,.keep,some true⟩)
  | 2 => if x.isNone then some ⟨4,.keep,.keep,.keep,none⟩
         else some ⟨3,.pop,.keep,.keep,none⟩
  | 3 => if x.isNone then some ⟨4,.keep,.keep,.keep,none⟩
         else some ⟨2,.pop,.push true,.keep,none⟩
  | _ => if r.isNone then some ⟨1,.keep,.keep,.keep,none⟩
         else some ⟨4,.push true,.pop,.keep,none⟩

private def frame (q : State 4) (n a o : ℕ) : Frame 4 := ⟨q,tally n,tally a,[],tally o⟩

private theorem half (n a o : ℕ) : Steps code (n+1) (frame 2 n a o) (frame 4 0 (a+n/2) o) := by
  match n with
  | 0 => exact .more rfl (.done _)
  | 1 => exact .more rfl (.more rfl (.done _))
  | n+2 =>
    have h:=Steps.more (g:=code) (f:=frame 2 (n+2) a o) (i:=⟨3,.pop,.keep,.keep,none⟩) rfl
      (Steps.more (i:=⟨2,.pop,.push true,.keep,none⟩) rfl (half n (a+1) o))
    rw [show a+(n+2)/2=a+1+n/2 by omega]
    exact h

private theorem restore (r a o : ℕ) : Steps code (r+1) (frame 4 a r o) (frame 1 (a+r) 0 o) := by
  induction r generalizing a with
  | zero => exact .more rfl (.done _)
  | succ r ih =>
    rw [show a+(r+1)=a+1+r by omega]
    exact .more rfl (ih (a+1))

private theorem join {n m a b c} (p : Steps code n a b) (q : Steps code m b c) :
    Steps code (m+n) a c := by
  induction p with
  | done => exact q
  | more h _ ih => exact .more h (ih q)

private theorem length_half (n : ℕ) (hn : 0<n) : n.size=(n/2).size+1 := by
  apply Nat.le_antisymm
  · apply Nat.size_le.mpr
    have := Nat.size_le.mp (show (n/2).size≤(n/2).size by rfl)
    rw [pow_succ]; omega
  · rcases Nat.exists_eq_succ_of_ne_zero (show n.size≠0 by
      intro z
      have := Nat.size_le.mp (show n.size ≤ 0 by omega)
      simp only [pow_zero] at this
      omega) with ⟨k,hk⟩
    rw [hk,Nat.succ_le_succ_iff,Nat.size_le]
    have h:=Nat.size_le.mp (show n.size≤k+1 by omega)
    rw [pow_succ] at h;omega

private theorem rounds (n o : ℕ) : ∃ t≤n*(2*n+4),Steps code t
    (frame 1 n 0 o) (frame 1 0 0 (o+n.size)) := by
  induction n using Nat.strong_induction_on generalizing o with
  | h n ih =>
    cases n with
    | zero => exact ⟨0,Nat.zero_le _,.done _⟩
    | succ n =>
      let a := n+1
      have lower : a/2<a := by dsimp [a];omega
      obtain ⟨t,ht,rest⟩ := ih (a/2) lower (o+1)
      have ops:=half a 0 (o+1)
      have back:=restore (a/2) 0 (o+1)
      simp only [Nat.zero_add] at ops back
      have path:= Steps.more (g:=code) (f:=frame 1 a 0 o) (i:=⟨2,.keep,.keep,.keep,some true⟩)
        rfl (join ops (join back rest))
      refine ⟨t+(a/2+1)+(a+1)+1,?_,?_⟩
      · have hb : a/2*(2*(a/2)+4) ≤ (a-1)*(2*a+4) := by gcongr; omega
        have eq : a*(2*a+4)=(a-1)*(2*a+4)+(2*a+4) := by
          dsimp [a];simp only [Nat.succ_mul]
        change _≤a*(2*a+4)
        omega
      · change Steps code _ _ (frame 1 0 0 (o+a.size))
        rw [length_half a (by omega),show o+(a/2).size.succ=o+1+(a/2).size by omega]
        exact path

def machine := compile (control code) 5

theorem exact (n : ℕ) : (execute machine (tally n) []).val=tally (Nat.clog 2 n) := by
  cases n with
  | zero =>
    exact execute_stack code 5 [] [] (.done _) rfl (by decide)
  | succ n =>
    have eq : Nat.clog 2 (n+1)=n.size := by
      apply Nat.le_antisymm
      · apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
        have:=Nat.size_le.mp (show n.size≤n.size by rfl)
        omega
      · apply Nat.size_le.mpr
        have:=Nat.le_pow_clog (by decide : 1<2) (n+1)
        omega
    obtain ⟨t,ht,h⟩:=rounds n 0
    rw [Nat.zero_add] at h
    have path := Steps.more (g:=code) (f:=initial 4 (tally (n+1)) []) (i:=⟨1,.pop,.keep,.keep,none⟩) rfl h
    apply Eq.trans (execute_stack code 5 _ _ path rfl ?_)
    · simp [frame,tally,eq]
    · simp only [tally,List.length_replicate,List.length_nil,Nat.add_zero]
      nlinarith only [ht,Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4),Nat.zero_le (n^5)]

end MostLikelyDelaunay.PrecisionLog
