-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.PolynomialBudget

namespace MostLikelyDelaunay.Rounding
open WordMachine StackTape TMTable Stacks
open scoped ParamArithmetic
abbrev tally (n : ℕ) := List.replicate n true

def code : Code 4 := fun (q,x,r,w)=>
  match q.val with
  | 0=>some ⟨1,.keep,.push true,.keep,none⟩
  | 1=>if r.isNone then some ⟨2,.keep,.keep,.keep,none⟩ else
       if x.isNone then some ⟨4,.keep,.keep,.keep,none⟩
       else some ⟨1,.pop,.pop,.push true,none⟩
  | 2=>if w.isNone then some ⟨1,.keep,.keep,.keep,none⟩
       else some ⟨3,.push true,.push true,.pop,none⟩
  | 3=>some ⟨2,.keep,.push true,.keep,none⟩
  | _=>if r.isSome then some ⟨4,.keep,.pop,.keep,some true⟩ else
       w.map (fun _=>⟨4,.keep,.keep,.pop,some true⟩)

private def f (q : State 4) (a b c o : ℕ) : Frame 4 := ⟨q,tally a,tally b,tally c,tally o⟩
private theorem join {i j x y z} (a : Steps code i x y) (b : Steps code j y z) : Steps code (i+j) x z := by
  induction a with
  | done=>simpa using b
  | more h _ ih=>rw [Nat.succ_add];exact .more h (ih b)

private theorem compareN (n a b c : ℕ) : Steps code n (f 1 (a+n) (b+n) c 0) (f 1 a b (c+n) 0) := by
  induction n generalizing c with
  | zero=>exact .done _
  | succ n ih=>
    apply Steps.more (i:=⟨1,.pop,.pop,.push true,none⟩) rfl
    rw [show c+(n+1)=c+1+n by omega]
    exact ih (c+1)

private theorem rebuild (n a b : ℕ) : Steps code (2*n+1) (f 2 a b n 0) (f 1 (a+n) (b+2*n) 0 0) := by
  induction n generalizing a b with
  | zero=>exact .more rfl (.done _)
  | succ n ih=>
    have h:=Steps.more (g:=code) (f:=f 2 a b (n+1) 0) (i:=⟨3,.push true,.push true,.pop,none⟩) rfl
      (Steps.more (i:=⟨2,.keep,.push true,.keep,none⟩) rfl (ih (a+1) (b+2)))
    convert h using 1
    congr 1 <;> omega

private theorem next (m r : ℕ) (h : r≤m) : Steps code (3*r+2) (f 1 m r 0 0) (f 1 m (2*r) 0 0) := by
  have a:=compareN r (m-r) 0 0
  have b:=Steps.more (g:=code) (f:=f 1 (m-r) 0 r 0) (i:=⟨2,.keep,.keep,.keep,none⟩) rfl (.done _)
  have c:=rebuild r (m-r) 0
  simp only [Nat.zero_add,Nat.sub_add_cancel h] at a c
  convert join (join a b) c using 1
  omega

private theorem emitW (c o : ℕ) : Steps code c (f 4 0 0 c o) (f 4 0 0 0 (o+c)) := by
  induction c generalizing o with
  | zero=>exact .done _
  | succ c ih=>
    apply Steps.more (i:=⟨4,.keep,.keep,.pop,some true⟩) rfl
    rw [show o+(c+1)=o+1+c by omega]
    exact ih (o+1)

private theorem emitR (b c o : ℕ) : Steps code (b+c) (f 4 0 b c o) (f 4 0 0 0 (o+b+c)) := by
  induction b generalizing o with
  | zero=>simpa only [Nat.zero_add,Nat.add_zero] using emitW c o
  | succ b ih=>
    rw [Nat.succ_add]
    apply Steps.more (i:=⟨4,.keep,.pop,.keep,some true⟩) rfl
    rw [show o+(b+1)+c=o+1+b+c by omega]
    exact ih (o+1)

private theorem last (m r : ℕ) (h : m<r) : Steps code (m+1+r) (f 1 m r 0 0) (f 4 0 0 0 r) := by
  have a:=compareN m 0 (r-m) 0
  simp only [Nat.zero_add,Nat.sub_add_cancel h.le] at a
  obtain ⟨s,hs⟩:=Nat.exists_eq_succ_of_ne_zero (show r-m≠0 by omega)
  rw [hs] at a
  have b:=Steps.more (g:=code) (f:=f 1 0 (s+1) m 0) (i:=⟨4,.keep,.keep,.keep,none⟩) rfl (.done _)
  have z:=join (join a b) (emitR (s+1) m 0)
  have eq:s+1+m=r:=by omega
  simpa only [Nat.zero_add,eq] using z

private theorem rounds (m j k : ℕ) (hj : j+k=Nat.clog 2 (m+1)) :
    ∃ t≤(k+1)*(5*(m+1)+2),Steps code t (f 1 m (2^j) 0 0) (f 4 0 0 0 (2^Nat.clog 2 (m+1))) := by
  induction k generalizing j with
  | zero=>
    simp only [Nat.add_zero] at hj
    subst j
    have fits:=Nat.le_pow_clog (by decide : 1<2) (m+1)
    have small:=ParamArithmetic.rounded_bound m
    exact ⟨_,by omega,last m _ (by omega)⟩
  | succ k ih=>
    have less:j<Nat.clog 2 (m+1):=by omega
    have h:=(Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mp less
    obtain ⟨t,ht,run⟩:=ih (j+1) (by omega)
    have a:=next m (2^j) (by omega)
    rw [pow_succ,Nat.mul_comm (2^j)] at run
    refine ⟨_,?_,join a run⟩
    rw [Nat.add_one_mul (k+1)];omega

def widthMachine := compile (control code) 7

theorem exact_rounding (m : ℕ) :
    (execute widthMachine (tally m) []).val=tally (2^Nat.clog 2 (m+1)) := by
  let j:=Nat.clog 2 (m+1)
  obtain ⟨t,ht,run⟩:=rounds m 0 j (by simp [j])
  have p:=Steps.more (g:=code) (f:=initial 4 (tally m) []) (i:=⟨1,.keep,.push true,.keep,none⟩) rfl run
  have le:j≤m+1:=(Nat.clog_le_iff_le_pow (by decide : 1<2)).2 Nat.lt_two_pow_self.le
  have h:=Nat.mul_le_mul_right (5*(m+1)+2) (Nat.add_le_add_right le 1)
  apply (execute_stack code 7 _ [] p rfl ?_).trans
  · simp [f,tally]
  · simp only [tally,List.length_replicate,List.length_nil,Nat.add_zero]
    have : 2*(t+1)≤(m+2)^5 := by nlinarith only [ht,h,Nat.zero_le m,Nat.zero_le (m^2),Nat.zero_le (m^3),Nat.zero_le (m^4),Nat.zero_le (m^5)]
    exact this.trans (Nat.pow_le_pow_right (by omega) (by decide : 5≤7))

def coarseMachine (F : SingleSchedule.Constants) := Compose.machine PolynomialBudget.machine
  (Compose.machine widthMachine (PolynomialBudget.lengthMachine (FaceCost.powP .var F.K)))

theorem exact_coarse (F : SingleSchedule.Constants) (w : Word)
    (degree : SingleConstruction.Degree (ClassesEncoding.decode w).val.1) :
    (execute (coarseMachine F) w []).val=tally ((ParamSchedule.coarse F).val
        (Suitable.budget (ClassesEncoding.decode w).val.1)) := by
  rw [coarseMachine,Compose.exact_result,PolynomialBudget.budget w degree,
    Compose.exact_result,exact_rounding,PolynomialBudget.unary_polynomial,ParamSchedule.coarse_val]
  simp [FaceCost.powP_at,FaceCost.P.atN,tally]

end MostLikelyDelaunay.Rounding
