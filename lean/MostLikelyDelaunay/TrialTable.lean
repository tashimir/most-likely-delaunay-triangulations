-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Stacks
import MostLikelyDelaunay.TMLink

namespace MostLikelyDelaunay.TrialTable
open WordMachine TMTable Stacks StackTape

inductive Tree where
  | result (b : Bool)
  | read (coin : Bool) (atEnd zero one : Tree)
  deriving DecidableEq, Inhabited

def nodes : Tree→List Tree
  | t@(.result _)=>[t]
  | t@(.read _ e a b)=>t::(nodes e++nodes a++nodes b)

def depth : Tree→ℕ
  | .result _=>1
  | .read _ e a b=>max (depth e) (max (depth a) (depth b))+1

def walk : Tree→Word→Word→Bool
  | .result b,_,_=>b
  | .read true e a b,x,r=>match r with | []=>walk e x [] | false::rs=>walk a x rs | true::rs=>walk b x rs
  | .read false e a b,x,r=>match x with | []=>walk e [] r | false::xs=>walk a xs r | true::xs=>walk b xs r

private theorem inside (t : Tree) : t∈nodes t := by cases t <;> exact List.mem_cons_self
private def goto (l : List Tree) (t : Tree) : State l.length :=
  ⟨l.idxOf t,Nat.lt_succ_of_le (List.idxOf_le_length ..)⟩
private def final (l : List Tree) : State l.length := ⟨l.length,Nat.lt_succ_self _⟩

def code (l : List Tree) : Code l.length := fun (q,x,r,_)=>do
  let op←l[q.val]?
  match op with
  | .result b=>some ⟨final l,.keep,.keep,.keep,some b⟩
  | .read coin e a b=>
    let bit:=if coin then r else x
    let dest:=match bit with | none=>e | some false=>a | some true=>b
    some ⟨goto l dest,if coin then .keep else .pop,if coin then .pop else .keep,.keep,none⟩

private theorem stopped (l : List Tree) (x r w : Word) :
    code l (final l,top x,top r,top w)=none := by simp [code,final]

private theorem table_hit (l : List Tree) (t : Tree) (h : t∈l) : l[(goto l t).val]?=some t := by
  simp [goto,h]

private theorem eval_tree (t : Tree) (l : List Tree) (sub : ∀ u∈nodes t,u∈l) (x r : Word) :
    ∃ n z,n≤depth t ∧ Steps (code l) n ⟨goto l t,x,r,[],[]⟩ z ∧
      code l (frameKey z)=none ∧ z.outRev=[walk t x r] := by
  induction t generalizing x r with
  | result b=>
    have h:=table_hit l (.result b) (sub _ (inside _))
    let f:Frame l.length:=⟨goto l (.result b),x,r,[],[]⟩
    let a:Instruction l.length:=⟨final l,.keep,.keep,.keep,some b⟩
    have get : code l (frameKey f)=some a := by simp [code,frameKey,f,h,a]
    exact ⟨1,advance f a,le_rfl,.more get (.done _),stopped ..,rfl⟩
  | read coin e a b ie ia ib=>
    let t:=Tree.read coin e a b
    let f:Frame l.length:=⟨goto l t,x,r,[],[]⟩
    have h:=table_hit l t (sub _ (inside _))
    have E:∀ u∈nodes e,u∈l:=fun u hu=>sub u (by simp [nodes,hu])
    have A:∀ u∈nodes a,u∈l:=fun u hu=>sub u (by simp [nodes,hu])
    have B:∀ u∈nodes b,u∈l:=fun u hu=>sub u (by simp [nodes,hu])
    let cont (u:Tree) : Instruction l.length:=⟨goto l u,if coin then .keep else .pop,if coin then .pop else .keep,.keep,none⟩
    let bit:=if coin then top r else top x
    let dest:=match bit with | none=>e | some false=>a | some true=>b
    have get : code l (frameKey f)=some (cont dest) := by simp [f,frameKey,code,h,cont,dest,bit];rfl
    suffices aft : ∃ n z,n≤max (depth e) (max (depth a) (depth b)) ∧
        Steps (code l) n (advance f (cont dest)) z ∧ code l (frameKey z)=none ∧ z.outRev=[walk t x r] by
      obtain ⟨n,z,le,path,halt,out⟩:=aft
      exact ⟨n+1,z,Nat.succ_le_succ le,.more get path,halt,out⟩
    have liftE:=Nat.le_max_left (depth e) (max (depth a) (depth b))
    have liftA:depth a≤max (depth e) (max (depth a) (depth b)):=le_max_of_le_right (le_max_left ..)
    have liftB:depth b≤max (depth e) (max (depth a) (depth b)):=le_max_of_le_right (le_max_right ..)
    cases coin with
    | false=>
      cases x with
      | nil=>obtain ⟨n,z,h,p,q,v⟩:=ie E [] r;exact ⟨n,z,h.trans liftE,p,q,v⟩
      | cons digitX xs=>cases digitX with
                     | false=>obtain ⟨n,z,h,p,q,v⟩:=ia A xs r;exact ⟨n,z,h.trans liftA,p,q,v⟩
                     | true=>obtain ⟨n,z,h,p,q,v⟩:=ib B xs r;exact ⟨n,z,h.trans liftB,p,q,v⟩
    | true=>
      cases r with
      | nil=>obtain ⟨n,z,h,p,q,v⟩:=ie E x [];exact ⟨n,z,h.trans liftE,p,q,v⟩
      | cons digitR rs=>cases digitR with
                     | false=>obtain ⟨n,z,h,p,q,v⟩:=ia A x rs;exact ⟨n,z,h.trans liftA,p,q,v⟩
                     | true=>obtain ⟨n,z,h,p,q,v⟩:=ib B x rs;exact ⟨n,z,h.trans liftB,p,q,v⟩

def machine (t : Tree) := compile (control (code (nodes t))) (2*depth t)

theorem execute_tree (t : Tree) (x r : Word) : (execute (machine t) x r).val=[walk t x r] := by
  have init : goto (nodes t) t=0 := by
    apply Fin.ext
    cases t <;> simp [nodes,goto]
  obtain ⟨n,z,cost,path,halt,out⟩:=eval_tree t (nodes t) (fun _ h=>h) x r
  rw [init] at path
  have ticks : 2*n≤(x.length+r.length+2)^(2*depth t) :=
    (Nat.mul_le_mul_left 2 cost).trans ((Nat.lt_two_pow_self (n:=2*depth t)).le.trans (Nat.pow_le_pow_left (by omega) _))
  exact (execute_stack _ _ _ _ path halt ticks).trans (by rw [out];rfl)

end MostLikelyDelaunay.TrialTable
