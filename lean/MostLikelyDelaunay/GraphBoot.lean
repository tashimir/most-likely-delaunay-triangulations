-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Subclock
import MostLikelyDelaunay.CoinsFuelCore

namespace MostLikelyDelaunay.GraphBoot
open WordMachine StackTape Registers

abbrev States := Stacks.size 4
def label (j : Fin 5) (a b : Cell) : TMTable.State States := Stacks.paused j a b none

private def flag : Op→Op
  | .push _=>.push true
  | .pop=>.pop
  | .keep=>.keep

private def flags (v : Word) := v.map (fun _=>true)
private theorem flag_apply (op : Op) (v : Word) :
    (flag op).apply (flags v)=flags (op.apply v) := by cases op <;> cases v <;> rfl

private def ops (x r ax ar vx vr : Op) : Fin 13→Op :=
  ![x,r,flag vx,vx,ax,ar,flag vr,vr,.keep,.keep,.keep,.keep,.keep]

private def instr (q : TMTable.State States) (x r ax ar vx vr : Op) : Instruction States 13 :=
  ⟨q,ops x r ax ar vx vr,none⟩

private def frame (q : TMTable.State States) (x r ax ar vx vr fuel : Word) : Frame States 13 :=
  ⟨q,![x,r,flags vx,vx,ax,ar,flags vr,vr,[],[],[],[],fuel],[]⟩

private theorem advance_instr (q q' : TMTable.State States) (x r ax ar vx vr fuel : Word)
    (u v a b c d : Op) :
    advance (frame q x r ax ar vx vr fuel) (instr q' u v a b c d)=
    frame q' (u.apply x) (v.apply r) (a.apply ax) (b.apply ar) (c.apply vx) (d.apply vr) fuel := by
  unfold advance frame instr
  congr 1
  funext j
  fin_cases j <;> first | exact flag_apply .. | rfl

private def transfer (j : Fin 5) (a b : Cell) (heads : Fin 13→Cell) : Option (Instruction States 13) :=
  let jump (i : Fin 5):=instr (label i a b) .keep .keep .keep .keep .keep .keep
  match j.val with
  | 0=>some (match heads 0 with | some z=>instr (label 0 a b) .pop .keep (.push z) .keep .keep .keep | none=>jump 1)
  | 1=>some (match heads 1 with | some z=>instr (label 1 a b) .keep .pop .keep (.push z) .keep .keep | none=>jump 2)
  | 2=>some (match heads 4 with | some z=>instr (label 2 a b) .keep .keep .pop .keep (.push z) .keep | none=>jump 3)
  | 3=>some (match heads 5 with | some z=>instr (label 3 a b) .keep .keep .keep .pop .keep (.push z) | none=>jump 4)
  | _=>none

def code : Code States 13 := fun q heads=>
  if q=0 then some (instr (label 0 (heads 0) (heads 1)) .pop .pop .keep .keep .keep .keep) else
  let t:=Stacks.resumeKey 4 q
  transfer t.1 t.2.1 t.2.2.1 heads

private theorem select_phase (j : Fin 5) (a b : Cell) (hs : Fin 13→Cell) :
    code (label j a b) hs=transfer j a b hs := by
  have neq : label j a b≠0 := by
    intro z
    have := congrArg Fin.val z
    simp only [label,Stacks.paused,Fin.val_zero] at this
    omega
  unfold code
  rw [ite_eq_right neq]
  simp only [label,Stacks.resume_paused]

private theorem phase0 (a b : Cell) (x r ax ar vx vr fuel : Word) :
    Steps code (x.length+1) (frame (label 0 a b) x r ax ar vx vr fuel)
      (frame (label 1 a b) [] r (x.reverse++ax) ar vx vr fuel) := by
  induction x generalizing ax with
  | nil=>
    apply Steps.more (i:=instr (label 1 a b) .keep .keep .keep .keep .keep .keep)
    · unfold action
      rw [show (frame (label 0 a b) [] r ax ar vx vr fuel).state=label 0 a b from rfl,select_phase]
      rfl
    · rw [advance_instr];exact .done _
  | cons h s ih=>
    apply Steps.more (i:=instr (label 0 a b) .pop .keep (.push h) .keep .keep .keep)
    · unfold action
      rw [show (frame (label 0 a b) (h::s) r ax ar vx vr fuel).state=label 0 a b from rfl,select_phase]
      rfl
    · rw [advance_instr]
      simp only [List.length_cons,Op.apply,List.tail_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (h::ax)

private theorem phase1 (a b : Cell) (x r ax ar vx vr fuel : Word) :
    Steps code (r.length+1) (frame (label 1 a b) x r ax ar vx vr fuel)
      (frame (label 2 a b) x [] ax (r.reverse++ar) vx vr fuel) := by
  induction r generalizing ar with
  | nil=>
    apply Steps.more (i:=instr (label 2 a b) .keep .keep .keep .keep .keep .keep)
    · unfold action
      rw [show (frame (label 1 a b) x [] ax ar vx vr fuel).state=label 1 a b from rfl,select_phase]
      rfl
    · rw [advance_instr];exact .done _
  | cons h s ih=>
    apply Steps.more (i:=instr (label 1 a b) .keep .pop .keep (.push h) .keep .keep)
    · unfold action
      rw [show (frame (label 1 a b) x (h::s) ax ar vx vr fuel).state=label 1 a b from rfl,select_phase]
      rfl
    · rw [advance_instr]
      simp only [List.length_cons,Op.apply,List.tail_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (h::ar)

private theorem phase2 (a b : Cell) (x r ax ar vx vr fuel : Word) :
    Steps code (ax.length+1) (frame (label 2 a b) x r ax ar vx vr fuel)
      (frame (label 3 a b) x r [] ar (ax.reverse++vx) vr fuel) := by
  induction ax generalizing vx with
  | nil=>
    apply Steps.more (i:=instr (label 3 a b) .keep .keep .keep .keep .keep .keep)
    · unfold action
      rw [show (frame (label 2 a b) x r [] ar vx vr fuel).state=label 2 a b from rfl,select_phase]
      rfl
    · rw [advance_instr];exact .done _
  | cons h s ih=>
    apply Steps.more (i:=instr (label 2 a b) .keep .keep .pop .keep (.push h) .keep)
    · unfold action
      rw [show (frame (label 2 a b) x r (h::s) ar vx vr fuel).state=label 2 a b from rfl,select_phase]
      rfl
    · rw [advance_instr]
      simp only [List.length_cons,Op.apply,List.tail_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (h::vx)

private theorem phase3 (a b : Cell) (x r ax ar vx vr fuel : Word) :
    Steps code (ar.length+1) (frame (label 3 a b) x r ax ar vx vr fuel)
      (frame (label 4 a b) x r ax [] vx (ar.reverse++vr) fuel) := by
  induction ar generalizing vr with
  | nil=>
    apply Steps.more (i:=instr (label 4 a b) .keep .keep .keep .keep .keep .keep)
    · unfold action
      rw [show (frame (label 3 a b) x r ax [] vx vr fuel).state=label 3 a b from rfl,select_phase]
      rfl
    · rw [advance_instr];exact .done _
  | cons h s ih=>
    apply Steps.more (i:=instr (label 3 a b) .keep .keep .keep .pop .keep (.push h))
    · unfold action
      rw [show (frame (label 3 a b) x r ax (h::s) vx vr fuel).state=label 3 a b from rfl,select_phase]
      rfl
    · rw [advance_instr]
      simp only [List.length_cons,Op.apply,List.tail_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (h::vr)

def input (x r fuel : Word) : Frame States 13 := frame 0 x r [] [] [] [] fuel

def terminal (x r fuel : Word) : Frame States 13 :=
  frame (label 4 x.head? r.head?) [] [] [] [] x.tail r.tail fuel

theorem initialized (x r fuel : Word) :
    Steps code (2*(x.tail.length+r.tail.length)+5) (input x r fuel) (terminal x r fuel) := by
  have first : Steps code 1 (input x r fuel)
      (frame (label 0 x.head? r.head?) x.tail r.tail [] [] [] [] fuel) := by
    apply Steps.more (i:=instr (label 0 x.head? r.head?) .pop .pop .keep .keep .keep .keep)
    · rfl
    · unfold input
      rw [advance_instr];exact .done _
  let a:=x.head?
  let b:=r.head?
  have A:=phase0 a b x.tail r.tail [] [] [] [] fuel
  have B:=phase1 a b [] r.tail x.tail.reverse [] [] [] fuel
  have C:=phase2 a b [] [] x.tail.reverse r.tail.reverse [] [] fuel
  have D:=phase3 a b [] [] [] r.tail.reverse x.tail [] fuel
  simp only [List.append_nil,List.reverse_reverse] at A B C D
  have path:=CoinsFuel.append_steps (CoinsFuel.append_steps (CoinsFuel.append_steps
    (CoinsFuel.append_steps first A) B) C) D
  simpa only [a,b,terminal,List.length_reverse,show 1+(x.tail.length+1)+(r.tail.length+1)+(x.tail.length+1)+(r.tail.length+1)
    =2*(x.tail.length+r.tail.length)+5 by omega] using path

theorem terminal_halt (x r fuel : Word) : action code (terminal x r fuel)=none := by
  unfold action
  rw [show (terminal x r fuel).state=label 4 x.head? r.head? from rfl,select_phase]
  rfl

def resume (p : Machine) (q : TMTable.State States) : TMTable.State (Stacks.size p.states) :=
  let t:=Stacks.resumeKey 4 q
  Stacks.paused (0 : TMTable.State p.states) t.2.1 t.2.2.1 none

private theorem load_head (w : Word) : (Tape.load w).head=w.head? := by cases w <;> rfl

private theorem load_four (w : Word) : Subclock.four (Tape.load w)=
    ![[],[],flags w.tail,w.tail] := by
  cases w with
  | nil=>rfl
  | cons a w=>
    funext j
    fin_cases j
    · rfl
    · rfl
    · change (w.map some).map _=flags w
      rw [List.map_map];rfl
    · change (w.map some).map _=w
      rw [List.map_map]
      exact List.map_id _

theorem same_registers (p : Machine) (x r : Word) (ticks : List Unit) :
    let z:=terminal x r (List.replicate ticks.length true)
    (⟨resume p z.state,z.words,z.outRev⟩ : Frame (Stacks.size p.states) 13)=
      Subclock.registers p ticks (start p x r) := by
  simp only [terminal,frame,resume,label,Stacks.resume_paused,Subclock.registers,start,
    load_head,load_four,List.head?_nil,List.tail_nil]
  rfl

end MostLikelyDelaunay.GraphBoot
