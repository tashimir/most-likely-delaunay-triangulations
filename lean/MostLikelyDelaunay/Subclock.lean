-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Registers
import MostLikelyDelaunay.Stacks

namespace MostLikelyDelaunay.Subclock
open WordMachine StackTape TMTable
open Registers

private def marked (c : Cell) := c.isSome
private def value (c : Cell) := c.getD false
def readCell (a b : Cell) : Cell := if a=some true then some (b.getD false) else none

private theorem reconstruct (xs : List Cell) :
    readCell (top (xs.map marked)) (top (xs.map value))=xs.head?.join := by
  cases xs with
  | nil=>rfl
  | cons c cs=>cases c <;> rfl

def four (t : Tape) : Fin 4→Word := ![t.leftRev.map marked,t.leftRev.map value,t.right.map marked,t.right.map value]
def moveOps (e : Edit) : Fin 4→Op := match e.move with
  | .left => ![.pop,.pop,.push (marked e.write),.push (value e.write)]
  | .right => ![.push (marked e.write),.push (value e.write),.pop,.pop]
  | .stay=>![.keep,.keep,.keep,.keep]

def newHead (e : Edit) (left right : Cell) : Cell :=
  match e.move with | .left=>left | .right=>right | .stay=>e.write

theorem four_update (t : Tape) (e : Edit) (j : Fin 4) :
    (moveOps e j).apply (four t j)=four (t.update e.write e.move) j := by
  obtain ⟨l,h,r⟩:=t;obtain ⟨w,m⟩:=e
  cases m <;> cases l <;> cases r <;> fin_cases j <;> rfl

theorem head_update (t : Tape) (e : Edit) :
    newHead e (readCell (top (four t 0)) (top (four t 1)))
      (readCell (top (four t 2)) (top (four t 3)))=(t.update e.write e.move).head := by
  change newHead e (readCell (top (t.leftRev.map marked)) (top (t.leftRev.map value)))
      (readCell (top (t.right.map marked)) (top (t.right.map value)))=_
  rw [reconstruct,reconstruct]
  obtain ⟨l,h,r⟩:=t;obtain ⟨w,m⟩:=e
  cases m <;> cases l <;> cases r <;> rfl

def join {α} (a b c : Fin 4→α) (last : α) : Fin 13→α :=
  ![a 0,a 1,a 2,a 3,b 0,b 1,b 2,b 3,c 0,c 1,c 2,c 3,last]

def registers (p : Machine) (fuel : List Unit) (c : Config p.states) :
    Frame (Stacks.size p.states) 13 :=
  ⟨Stacks.paused c.state c.x.head c.r.head c.w.head,
    join (four c.x) (four c.r) (four c.w) (List.replicate fuel.length true),c.outRev⟩

def enabled {s} (k : Key s) (row : Rule s) : Bool :=
  k.1==row.state && k.2.1==row.readX && k.2.2.1==row.readR && k.2.2.2==row.readW

def interpreter (p : Machine) : Code (Stacks.size p.states) 13 := fun q heads=>
  if (heads 12).isSome then do
    let i←p.rules.find? (enabled (Stacks.resumeKey p.states q))
    let nx:=newHead i.x (readCell (heads 0) (heads 1)) (readCell (heads 2) (heads 3))
    let nr:=newHead i.r (readCell (heads 4) (heads 5)) (readCell (heads 6) (heads 7))
    let nw:=newHead i.w (readCell (heads 8) (heads 9)) (readCell (heads 10) (heads 11))
    return ⟨Stacks.paused i.next nx nr nw,join (moveOps i.x) (moveOps i.r) (moveOps i.w) .pop,i.emit⟩
  else none

theorem exhausted (p : Machine) (c : Config p.states) :
    action (interpreter p) (registers p [] c)=none := rfl

theorem step_code (p : Machine) (c : Config p.states) (fuel : List Unit) :
    action (interpreter p) (registers p (()::fuel) c) =
      (p.rules.find? c.matches).map (fun i=>
        (⟨(registers p fuel (c.next i)).state,join (moveOps i.x) (moveOps i.r) (moveOps i.w) .pop,i.emit⟩ :
          Instruction (Stacks.size p.states) 13)) := by
  simp only [action,interpreter,registers,Stacks.resume_paused]
  change (do
    let i←p.rules.find? c.matches
    pure (⟨Stacks.paused i.next
      (newHead i.x (readCell (top (four c.x 0)) (top (four c.x 1))) (readCell (top (four c.x 2)) (top (four c.x 3))))
      (newHead i.r (readCell (top (four c.r 0)) (top (four c.r 1))) (readCell (top (four c.r 2)) (top (four c.r 3))))
      (newHead i.w (readCell (top (four c.w 0)) (top (four c.w 1))) (readCell (top (four c.w 2)) (top (four c.w 3)))),
       join (moveOps i.x) (moveOps i.r) (moveOps i.w) .pop,i.emit⟩ :
         Instruction (Stacks.size p.states) 13))=_
  cases found : p.rules.find? c.matches with
  | none=>rfl
  | some i=>simp only [Option.map_some,pure,head_update];rfl

private theorem advances (p : Machine) (c : Config p.states) (fuel : List Unit) (i : Rule p.states) :
    advance (registers p (()::fuel) c) ⟨(registers p fuel (c.next i)).state,
      join (moveOps i.x) (moveOps i.r) (moveOps i.w) .pop,i.emit⟩=registers p fuel (c.next i) := by
  dsimp only [advance,registers,Config.next]
  congr 1
  funext j
  fin_cases j <;> first | exact four_update .. | rfl

theorem run_exact (p : Machine) (c : Config p.states) (fuel : List Unit) :
    ∃ n z,n≤fuel.length ∧ Steps (interpreter p) n (registers p fuel c) z ∧
    action (interpreter p) z=none ∧ z.outRev=(simulate p fuel c).val := by
  induction fuel generalizing c with
  | nil=>exact ⟨0,_,by decide,.done _,exhausted ..,rfl⟩
  | cons u fs ih=>
    cases u
    cases eq:p.rules.find? c.matches with
    | none=>exact ⟨0,_,Nat.zero_le _,.done _,by rw [step_code,eq];rfl,by simp [simulate,eq,registers]⟩
    | some i=>
      obtain ⟨n,z,le,steps,stop,out⟩:=ih (c.next i)
      refine ⟨n+1,z,Nat.succ_le_succ le,.more (by rw [step_code,eq];rfl) ?_,stop,?_⟩
      · rw [advances];exact steps
      · simpa only [simulate,eq] using out

theorem execute_exact (p : Machine) (x r : Word) :
    let u:=(clock (base x r) p.exponent).val
    ∃ n z,n≤(x.length+r.length+2)^p.exponent ∧
      Steps (interpreter p) n (registers p u (start p x r)) z ∧
      action (interpreter p) z=none ∧ z.outRev.reverse=(execute p x r).val := by
  obtain ⟨n,z,h,path,stop,out⟩:=run_exact p (start p x r) (clock (base x r) p.exponent).val
  exact ⟨n,z,by simpa only [clock_length,base,List.length_replicate] using h,path,stop,congrArg List.reverse out⟩

end MostLikelyDelaunay.Subclock
