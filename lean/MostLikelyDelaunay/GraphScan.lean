-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.TMTable

namespace MostLikelyDelaunay.GraphScan
open WordMachine TMTable

structure Pass (s : ℕ) where
  move : Fin (s+1) → Bool → Fin (s+1) × Option Bool
  finish : Fin (s+1) → Option Bool

def prepend (b : Option Bool) (xs : Word) := b.elim xs (·::xs)

def scan {s : ℕ} (p : Pass s) (q : Fin (s+1)) : Word → Word
  | []=>prepend (p.finish q) []
  | b::bs=>let z:=p.move q b; prepend z.2 (scan p z.1 bs)

def ctrl {s : ℕ} (p : Pass s) : Control s
  | (_,_,_,some _) => none
  | (q,none,r,none) =>
    some ⟨q,⟨none,.stay⟩,⟨r,.stay⟩,⟨some true,.stay⟩,p.finish q⟩
  | (q,some b,r,none) =>
    let z:=p.move q b
    some ⟨z.1,⟨some b,.right⟩,⟨r,.stay⟩,⟨none,.stay⟩,z.2⟩

def machine {s : ℕ} (p : Pass s) : Machine := compile (ctrl p) 1

private def cursor (left : List Cell) (xs : Word) : Tape :=
  {Tape.load xs with leftRev:=left}

private def atHead {s : ℕ} (q : Fin (s+1)) (xs : Word) (left : List Cell)
    (coins : Tape) (out : Word) : Config s := ⟨q,cursor left xs,coins,Tape.load [],out⟩

theorem run_scan {s : ℕ} (p : Pass s) (xs : Word) (q : Fin (s+1)) (left : List Cell)
    (coins : Tape) (out : Word) :
    ∃ z, Runs (ctrl p) (xs.length+1) (atHead q xs left coins out) z ∧
       ctrl p (key z)=none ∧ z.outRev=(scan p q xs).reverse++out := by
  induction xs generalizing q left out with
  | nil=>
    let z : Config s:=⟨q,cursor left [],coins,⟨[],some true,[]⟩,prepend (p.finish q) out⟩
    refine ⟨z,.more ?_ (.done z),rfl,?_⟩
    · cases e:p.finish q <;> simp [step,key,ctrl,atHead,Config.next,cursor,pack,Tape.load,Tape.update,z,prepend,e]
    · cases e:p.finish q <;> simp [z,scan,prepend,e]
  | cons b bs ih=>
    let a:=p.move q b
    let out':=prepend a.2 out
    let c':=atHead a.1 bs (some b::left) coins out'
    obtain ⟨z,tail,halt,last⟩:=ih a.1 (some b::left) out'
    refine ⟨z,.more (c':=c') ?_ tail,halt,?_⟩
    · cases e:a.2 <;> cases bs <;> simp [a] at e <;> simp [step,key,ctrl,atHead,Config.next,cursor,pack,
        Tape.load,Tape.update,c',out',a,prepend,e]
    · rw [last]
      cases e:a.2 <;> simp [a] at e <;> simp [out',a,scan,prepend,e,List.append_assoc]

theorem execute_scan {s : ℕ} (p : Pass s) (x r : Word) :
    (execute (machine p) x r).val=scan p 0 x := by
  obtain ⟨z,hr,hstop,hout⟩:=run_scan p x 0 [] (Tape.load r) []
  have initial : atHead (s:=s) 0 x [] (Tape.load r) []=start (machine p) x r := by cases x <;> rfl
  rw [initial] at hr
  rw [machine,run_clock _ 1 x r hr hstop (by simp;omega),hout];simp

theorem linear_work {s : ℕ} (p : Pass s) (x r : Word) :
    (execute (machine p) x r).cost≤(2*(tick (machine p)+1)+26)*(x.length+r.length+2) := by
  let m:=machine p
  let n:=x.length+r.length+2
  let b:=base x r
  let ticks:=(clock b m.exponent).val
  let run:=simulate m ticks (start m x r)
  have lticks : ticks.length=n := by simp [ticks,b,m,machine,compile,clock_length,base,n]
  have clockwork : (clock b m.exponent).cost=6*n+4 := by
    change (clock b 1).cost=6*n+4
    simp [clock,copies_spec,b,base,n,Nat.mul_comm]
    omega
  obtain ⟨out,work⟩:=simulate_bound m ticks (start m x r)
  change run.val.length≤0+ticks.length at out
  change run.cost≤(ticks.length+1)*(tick m+1) at work
  rw [lticks] at out work
  change 12*n+(clock b m.exponent).cost+run.cost+2*run.val.length+2≤(2*(tick m+1)+26)*n
  rw [clockwork]
  have hn : 2≤n:=by dsimp only [n];omega
  nlinarith only [work,out,hn,Nat.mul_le_mul_right (tick m+1) (show 1≤n by omega)]

end MostLikelyDelaunay.GraphScan
