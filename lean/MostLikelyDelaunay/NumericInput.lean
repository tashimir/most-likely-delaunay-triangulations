-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.NumericWire

namespace MostLikelyDelaunay.NumericInput

open WordMachine Stacks StackTape TMCall TMTable
open TMRegisterScan QueryDigits QueryWriter
open NumericScale NumericWire

def input (q : ℚ) (e : ℕ) : Word := List.replicate e true ++ false :: signedInput q

private def tally : Code 1 := fun (q,x,_,_) =>
  if q=0 then x.map (fun b=>⟨if b then 0 else 1,.pop,.keep,if b then .push true else .keep,none⟩) else none

private theorem tally_steps (e : ℕ) (x w o : Word) :
    Steps tally (e+1) (frame 0 ⟨List.replicate e true++false::x,[],w,o⟩)
      (frame 1 ⟨x,[],List.replicate e true++w,o⟩) := by
  induction e generalizing w with
  | zero => exact .more rfl (.done _)
  | succ e ih =>
    have h:=Steps.more (g:=tally) (f:=frame 0 ⟨true::(List.replicate e true++false::x),[],w,o⟩)
      (i:=⟨0,.pop,.keep,.push true,none⟩) rfl (ih (true::w))
    have move : List.replicate e true++(true::w) = true::(List.replicate e true++w) := by
      calc _ = List.replicate (e+1) true++w := by rw [List.replicate_succ']; simp
           _ = _ := by rw [List.replicate_succ];rfl
    simpa only [List.replicate_succ,List.cons_append,move] using h

private def sig : Code 1 := fun (q,x,_,_) =>
  if q=0 then x.map (fun b=>⟨1,.pop,.keep,.keep,some b⟩) else none

private def parse (fromX : Bool) : Code 2 := fun (q,x,_,w) =>
  let a:=if fromX then x else w
  let px:=if fromX then Op.pop else .keep
  let pw:=if fromX then Op.keep else .pop
  if q=0 then a.map (fun b=>⟨if b then 1 else 2,px,.keep,pw,none⟩)
  else if q=1 then a.map (fun b=>⟨0,px,.push b,pw,none⟩) else none

private def order (fromX : Bool) (source dest spare o : Word) : Data :=
  if fromX then ⟨source,dest,spare,o⟩ else ⟨spare,dest,source,o⟩

private theorem parse_steps (fromX : Bool) (v extra d t o : Word) :
    Steps (parse fromX) (2*v.length+1) (frame 0 (order fromX (record v++extra) d t o))
      (frame 2 (order fromX extra (v.reverse++d) t o)) := by
  induction v generalizing d with
  | nil => cases fromX <;> exact .more rfl (.done _)
  | cons b bs ih =>
    have h:=ih (b::d)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show 2*(b::bs).length+1=2*bs.length+1+1+1 by simp;omega]
    cases fromX <;> exact .more rfl (.more rfl h)

private theorem read_digits (fromX : Bool) (v extra d t o : Word) :
    Contract (fromStacks (parse fromX)) (2*(2*v.length+1)) (order fromX (record v++extra) d t o)
      (order fromX extra (v.reverse++d) t o) :=
  of_steps _ _ _ (parse_steps fromX v extra d t o) (by cases fromX <;> rfl)

private def dropZero : Code 1 := fun (q,_,r,_) =>
  if q=0 then some ⟨1,.keep,if r=some false then .pop else .keep,.keep,none⟩ else none

private theorem leading (n : ℕ) (hne : n≠0) : n.bits.reverse.head?=some true := by
  induction n using Nat.binaryRec' with
  | zero => exact (hne rfl).elim
  | bit b n ok ih =>
    rw [Nat.bits_append_bit n b ok,List.reverse_cons]
    by_cases nz : n=0
    · subst n; simp [ok rfl]
    · have h:=ih nz
      cases eqn : n.bits.reverse with
      | nil => rw [eqn] at h; contradiction
      | cons b bs => simpa only [eqn,List.cons_append,List.head?_cons] using h

private theorem fix_zero (n : ℕ) (x w o : Word) :
    Contract (fromStacks dropZero) 2 ⟨x,(binary n).reverse,w,o⟩ ⟨x,n.bits.reverse,w,o⟩ := by
  apply of_steps dropZero (n:=1) (i:=1) _ _
  · rw [binary_padded]
    by_cases nz : n=0
    · subst n; exact .more rfl (.done _)
    · have h:=leading n nz
      have pad : padded n.bits = n.bits := by
        cases eqn : n.bits with
        | nil => simp [eqn] at h
        | cons => rfl
      rw [pad]
      have keyeq : dropZero (frameKey (frame 0 ⟨x,n.bits.reverse,w,o⟩)) =
          some ⟨1,.keep,.keep,.keep,none⟩ := by simp [dropZero,frameKey,frame,top,h]
      exact .more keyeq (.done _)
  · rfl

private def packDen : Code 4 := fun (q,x,_,_) =>
  if q=0 then some ⟨1,.keep,.keep,.push false,none⟩
  else if q=1 then x.map (fun b=>⟨if b then 2 else 4,.pop,.keep,.keep,none⟩)
  else if q=2 then x.map (fun b=>⟨3,.pop,.keep,.push b,none⟩)
  else if q=3 then some ⟨1,.keep,.keep,.push true,none⟩ else none

private theorem pack_loop (v r done fuel o : Word) :
    Steps packDen (3*v.length+1) (frame 1 ⟨record v,r,record done++fuel,o⟩)
      (frame 4 ⟨[],r,record (v.reverse++done)++fuel,o⟩) := by
  induction v generalizing done with
  | nil => exact .more rfl (.done _)
  | cons b bs ih =>
    have h:=ih (b::done)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show 3*(b::bs).length+1=3*bs.length+1+1+1+1 by simp;omega]
    exact .more rfl (.more rfl (.more rfl h))

private theorem packed (v r w o : Word) : Contract (fromStacks packDen) (2*(3*v.length+2))
    ⟨record v,r,w,o⟩ ⟨[],r,record v.reverse++w,o⟩ := by
  apply of_steps packDen (i:=4) _ _
  · have h:=pack_loop v r [] w o
    rw [List.append_nil] at h
    exact .more rfl h
  · rfl

def reader : Routine := seq (seq (seq (seq (seq (seq (fromStacks tally) (fromStacks sig))
  (fromStacks (parse true))) (fromStacks dropZero)) (fromStacks packDen))
  (fromStacks TMRegisterScan.restore)) (fromStacks (parse false))

private theorem pos_digits (n : ℕ) (hn : n≠0) : binary n=n.bits := by
  rw [binary_padded]
  have h:=leading n hn
  cases eqn : n.bits with
  | nil => simp [eqn] at h
  | cons => rfl

private theorem binary_lower (n : ℕ) : n.bits.length≤(binary n).length := by
  rw [binary_padded]; cases n.bits <;> simp [padded]

private theorem binary_upper (n : ℕ) : (binary n).length≤n.bits.length+1 := by
  rw [binary_padded]; cases n.bits <;> simp [padded]

theorem reads_input (q : ℚ) (e : ℕ) :
    ∃ n≤10*((input q e).length+1), Contract reader n ⟨input q e,[],[],[]⟩
      (tapes q (List.replicate e true) [decide (q.num<0)]) := by
  let a:=binary q.num.natAbs
  let b:=binary q.den
  let s:=decide (q.num<0)
  let fuel:=List.replicate e true
  have p₁:=of_steps tally _ _ (tally_steps e (signedInput q) [] []) (by rfl)
  simp only [List.append_nil] at p₁
  have p₂ : Contract (fromStacks sig) 2 ⟨signedInput q,[],fuel,[]⟩
      ⟨record a++record b,[],fuel,[s]⟩ := by
    apply of_steps sig (n:=1) (i:=1) _ _
    · exact .more rfl (.done _)
    · rfl
  have p₃:=read_digits true a (record b) [] fuel [s]
  simp only [order,ite_true,List.append_nil] at p₃
  have p₄:=fix_zero q.num.natAbs (record b) fuel [s]
  have p₅:=packed b q.num.natAbs.bits.reverse fuel [s]
  have p₆:=restore_ok q.num.natAbs.bits.reverse [] (record b.reverse++fuel) [s]
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at p₆
  have p₇:=read_digits false b.reverse fuel [] q.num.natAbs.bits [s]
  simp only [order,Bool.false_eq_true,ite_false,List.length_reverse,List.reverse_reverse,List.append_nil] at p₇
  have path:=(((((p₁.seq p₂).seq p₃).seq p₄).seq p₅).seq p₆).seq p₇
  have db : b=q.den.bits := pos_digits _ q.den_nz
  rw [db] at path
  refine ⟨_,?_,path⟩
  have low:=binary_lower q.num.natAbs
  have size : (input q e).length=e+(2*a.length+2*b.length+4) := by
    simp [input,signedInput,Bootstrap.record_size,a,b]; omega
  rw [size,← db]
  dsimp only [a,b] at *
  omega

def program : Routine := seq reader scaleAndWrite

theorem whole_run (q : ℚ) (e : ℕ) :
    ∃ t≤30*((input q e).length+1), Contract program t ⟨input q e,[],[],[]⟩
      ⟨[],[],[],(signedInput (q*2^e)).reverse⟩ := by
  obtain ⟨n,budget,p⟩:=reads_input q e
  let fuel:=List.replicate e true
  have written:=writes_scale q fuel []
  simp only [fuel,List.length_replicate,List.append_nil] at written
  have path:=p.seq written
  have high:=digits_bound q e
  have ha:=binary_upper (q*2^e).num.natAbs
  have hb:=binary_upper (q*2^e).den
  have la:=binary_lower q.num.natAbs
  have lb:=binary_lower q.den
  have sz : (input q e).length=e+2*(binary q.num.natAbs).length+2*(binary q.den).length+4 := by
    simp [input,signedInput,Bootstrap.record_size];omega
  refine ⟨_,?_,path⟩
  rw [sz] at budget ⊢
  omega

theorem whole_coordinate (q : ℚ) (e : ℕ) :
    (execute (compile program.control 31) (input q e) []).val = signedInput (q*2^e) := by
  obtain ⟨t,ht,path⟩:=whole_run q e
  have fed:=output 30 1 path (by simpa only [List.length_nil,Nat.add_zero,pow_one] using ht)
  simpa only [List.reverse_reverse] using fed

open scoped ParamArithmetic in
theorem scheduled_coordinate (F : SingleSchedule.Constants) (i : ScheduleParams.Input) (q : ℚ) :
    (execute (compile program.control 31) (input q ((NumericFinish.exponent F).val i)) []).val =
      signedInput (q / (ScheduleParams.sig F).val i) := by
  rw [whole_coordinate,NumericFinish.sig_eq]
  simp [div_eq_mul_inv]

end MostLikelyDelaunay.NumericInput
