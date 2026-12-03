-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.PolynomialBounds
import MostLikelyDelaunay.BitArithmeticWords

namespace MostLikelyDelaunay.WordMachine
open BitArithmeticWords PolynomialBounds FaceCost

abbrev Word := List Bool
abbrev Cell := Option Bool

inductive Motion where
  | left | stay | right
  deriving DecidableEq

structure Tape where
  leftRev : List Cell
  head : Cell
  right : List Cell

def Tape.load (bits : Word) : Tape :=
  match bits with
  | [] => ⟨[],none,[]⟩
  | b::bs => ⟨[],some b,bs.map some⟩

def Tape.update (t : Tape) (write : Cell) : Motion → Tape
  | .stay => ⟨t.leftRev,write,t.right⟩
  | .left => match t.leftRev with
    | [] => ⟨[],none,write::t.right⟩
    | b::bs => ⟨bs,b,write::t.right⟩
  | .right => match t.right with
    | [] => ⟨write::t.leftRev,none,[]⟩
    | b::bs => ⟨write::t.leftRev,b,bs⟩

structure Edit where
  write : Cell
  move : Motion

structure Rule (states : ℕ) where
  state : Fin (states+1)
  readX : Cell
  readR : Cell
  readW : Cell
  next : Fin (states+1)
  x : Edit
  r : Edit
  w : Edit
  emit : Option Bool

structure Machine where
  states : ℕ
  rules : List (Rule states)
  exponent : ℕ

structure Config (states : ℕ) where
  state : Fin (states+1)
  x : Tape
  r : Tape
  w : Tape
  outRev : Word

def start (p : Machine) (x r : Word) : Config p.states :=
  ⟨0,Tape.load x,Tape.load r,Tape.load [],[]⟩

def Config.matches {s : ℕ} (c : Config s) (i : Rule s) : Bool :=
  c.state == i.state && c.x.head == i.readX && c.r.head == i.readR && c.w.head == i.readW

def Config.next {s : ℕ} (c : Config s) (i : Rule s) : Config s :=
  ⟨i.next,c.x.update i.x.write i.x.move,c.r.update i.r.write i.r.move,
    c.w.update i.w.write i.w.move,match i.emit with | none => c.outRev | some b => b::c.outRev⟩

def tick (p : Machine) : ℕ := 64*(p.states+2)*(p.rules.length+1)

def simulate (p : Machine) : List Unit → Config p.states → Meter Word
  | [], c => ⟨c.outRev,1⟩
  | _::fuel, c => match p.rules.find? c.matches with
    | none => ⟨c.outRev,tick p⟩
    | some row => let z := simulate p fuel (c.next row); ⟨z.val,z.cost+tick p⟩

theorem simulate_bound (p : Machine) (fuel : List Unit) (c : Config p.states) :
    (simulate p fuel c).val.length ≤ c.outRev.length+fuel.length ∧
    (simulate p fuel c).cost ≤ (fuel.length+1)*(tick p+1) := by
  induction fuel generalizing c with
  | nil => simp [simulate]
  | cons u fuel ih =>
    simp only [simulate,List.length_cons]
    split
    · constructor
      · simp
      · change tick p ≤ (fuel.length+1+1)*(tick p+1)
        nlinarith [Nat.zero_le (fuel.length*(tick p+1))]
    · rename_i row eqn
      obtain ⟨size,time⟩ := ih (c.next row)
      have one : (c.next row).outRev.length ≤ c.outRev.length+1 := by
        cases h : row.emit <;> simp [Config.next,h]
      constructor
      · change (simulate p fuel (c.next row)).val.length ≤ _
        omega
      · nlinarith

def copies (ys : List Unit) : List Unit → Meter (List Unit)
  | [] => ⟨[],1⟩
  | _::xs => let z:=copies ys xs; ⟨ys++z.val,z.cost+2*ys.length+4⟩

theorem copies_spec (ys xs : List Unit) :
    (copies ys xs).val.length=xs.length*ys.length ∧
    (copies ys xs).cost=xs.length*(2*ys.length+4)+1 := by
  induction xs with
  | nil => simp [copies]
  | cons u xs ih =>
    constructor <;> simp only [copies,List.length_cons,List.length_append,ih.1,ih.2] <;> ring

def clock (base : List Unit) : ℕ → Meter (List Unit)
  | 0 => ⟨[()],2⟩
  | d+1 => let a:=clock base d; let b:=copies a.val base; ⟨b.val,a.cost+b.cost+1⟩

theorem clock_length (base : List Unit) (d : ℕ) :
    (clock base d).val.length=base.length^d := by
  induction d with
  | zero => simp [clock]
  | succ d ih =>
    simp [clock,(copies_spec _ _).1,ih,pow_succ,Nat.mul_comm]

theorem clock_bound (d : ℕ) : Bound List.length (fun base=>(clock base d).cost) := by
  induction d with
  | zero => exact const _ 2
  | succ d ih =>
    let n := @List.length Unit
    have size : Bound n (fun x : List Unit=>x.length^d) := (input n).applyP (powP .var d) |>.weaken
      (by intro x; simp only [P.atN,powP_at,n]; exact le_rfl)
    have b := (input n).mul (((const n 2).mul size).add (const n 4))
    apply ((ih.add (b.add (const n 1))).add (const n 1)).weaken
    intro x
    simp only [clock,(copies_spec _ _).2,clock_length,n]
    exact le_rfl

def base (x r : Word) : List Unit := List.replicate (x.length+r.length+2) ()

def execute (p : Machine) (x r : Word) : Meter Word :=
  let ticks:=clock (base x r) p.exponent
  let z:=simulate p ticks.val (start p x r)
  ⟨z.val.reverse, 12*(x.length+r.length+2)+ticks.cost+z.cost+2*z.val.length+2⟩

theorem cost (p : Machine) : ∃ C d : ℕ,∀ x r : Word,
    (execute p x r).val.length+(execute p x r).cost ≤ C*(x.length+r.length+1)^d := by
  let n := fun z : Word×Word=>z.1.length+z.2.length
  let b := fun z : Word×Word=>base z.1 z.2
  have B : Bound n (fun z=>(b z).length) :=
    ((input n).add (const n 2)).weaken (by intro z; simp [b,base,n])
  have ticks : Bound n (fun z=>(clock (b z) p.exponent).val.length) :=
    (B.applyP (powP .var p.exponent)).weaken
      (by intro z; simp only [powP_at,P.atN,clock_length]; exact le_rfl)
  have init := (const n 12).mul B
  have setup := (clock_bound p.exponent).after b B
  have run := (ticks.add (const n 1)).mul (const n (tick p+1))
  obtain ⟨C,d,h⟩:=(((((ticks.add init).add setup).add run).add ((const n 2).mul ticks)).add (const n 2)).power
  refine ⟨C,d,fun x r=>?_⟩
  obtain ⟨hout,hcost⟩:=simulate_bound p (clock (base x r) p.exponent).val (start p x r)
  change (simulate p (clock (base x r) p.exponent).val (start p x r)).val.length ≤
    0+(clock (base x r) p.exponent).val.length at hout
  rw [Nat.zero_add] at hout
  have H:=h (x,r)
  simp only [n,b] at H
  rw [show (base x r).length=x.length+r.length+2 by simp [base]] at H
  simp only [execute,List.length_reverse]
  omega

end MostLikelyDelaunay.WordMachine
