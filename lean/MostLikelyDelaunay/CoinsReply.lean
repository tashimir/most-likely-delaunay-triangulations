-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.FaceWire
import MostLikelyDelaunay.TMCall

namespace MostLikelyDelaunay.CoinsReply
open TMTable WordMachine StackTape TMCall Stacks

def valid (k : ℕ) (unfinished : Bool) : Word → Bool
  | [] => !unfinished && decide (k%3=0)
  | false::xs => valid (k+1) false xs
  | [true] => false
  | true::_::xs => valid k true xs

private def check (k : ℕ) (unfinished : Bool) : Option (List ℕ)→Bool
  | none=>false
  | some []=> !unfinished && decide (k%3=0)
  | some (a::xs)=>decide ((k+(a::xs).length)%3=0)

theorem valid_parse (k : ℕ) (unfinished : Bool) (w : Word) :
    valid k unfinished w=check k unfinished (Words.parse w) := by
  induction w using Words.parse.induct generalizing k unfinished with
  | case1=>rfl
  | case2 xs ih=>
    rw [valid,ih,Words.parse]
    cases h:Words.parse xs with
    | none=>rfl
    | some vs=>cases vs with
      | nil=>simp [check]
      | cons h t=>simp only [Option.map_some,check,List.length_cons];congr 2;omega
  | case3=>rfl
  | case4 b xs ih=>
    rw [valid,ih,Words.parse]
    cases h:Words.parse xs with
    | none=>rfl
    | some vs=>cases vs <;> rfl

private theorem triple_check (ns : List ℕ) :
    (FaceWire.triples ns).val.isSome=decide (ns.length%3=0) := by
  induction ns using FaceWire.triples.induct with
  | case1=>rfl
  | case2=>rfl
  | case3=>rfl
  | case4 a b c ns ih=>
    change ((FaceWire.triples ns).val.map _).isSome=_
    rw [Option.isSome_map,ih]
    rw [show (a::b::c::ns).length%3=ns.length%3 by simp only [List.length_cons]; omega]

theorem valid_decode (w : Word) : valid 0 false w=(FaceWire.decode w).val.isSome := by
  rw [valid_parse]
  change check 0 false (Words.parse w)=(FaceWire.unpack (Words.read w).val).val.isSome
  rw [Words.read_value]
  cases h:Words.parse w with
  | none=>rfl
  | some vs=>
    change check 0 false (some vs)=(FaceWire.triples vs).val.isSome
    rw [triple_check]
    cases vs <;> simp [check]

abbrev scanning (k : ℕ) (p : Bool) : State 11 :=
  ⟨k%3+(if p then 3 else 0),by have:=Nat.mod_lt k (by decide:0<3);cases p <;> simp_all <;> omega⟩
abbrev digit (k : ℕ) : State 11 := ⟨6+k%3,by have:=Nat.mod_lt k (by decide:0<3);omega⟩
abbrev rewind (b : Bool) : State 11 := if b then 10 else 9
private def eat (q : State 11) (b : Bool) : Instruction 11 := ⟨q,.pop,.keep,.push b,none⟩
private def go (q : State 11) : Instruction 11 := ⟨q,.keep,.keep,.keep,none⟩

def code : Code 11 := fun (q,x,_,w)=>
  if q.val<6 then
    match x with
    | some false=>some (eat (scanning (q.val+1) false) false)
    | some true=>some (eat (digit q.val) true)
    | none=>some (go (rewind (decide (q.val=0))))
  else if q.val<9 then
    match x with
    | some b=>some (eat (scanning q.val true) b)
    | none=>some (go (rewind false))
  else if q.val<11 then
    match w with
    | some b=>some ⟨q,.push b,.keep,.pop,none⟩
    | none=>some ⟨11,.keep,.keep,.push (decide (q.val=10)),none⟩
  else none

private theorem reduced (k : ℕ) (p : Bool) : scanning k p=scanning (k%3) p := by apply Fin.ext;simp
private theorem digit_reduced (k : ℕ) : digit k=digit (k%3) := by apply Fin.ext;simp
private theorem succ_reduced (k : ℕ) (p : Bool) : scanning (k+1) p=scanning (k%3+1) p := by
  apply Fin.ext
  change k.succ%3+_= (k%3+1)%3+_
  congr 1
  omega

private theorem cases3 (n : ℕ) : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega

private theorem at_false (k : ℕ) (p : Bool) (r w : Cell) :
    code (scanning k p,some false,r,w)=some (eat (scanning (k+1) false) false) := by
  rw [reduced k p,succ_reduced]
  rcases cases3 k with h|h|h <;> rw [h] <;> cases p <;> rfl

private theorem at_true (k : ℕ) (p : Bool) (r w : Cell) :
    code (scanning k p,some true,r,w)=some (eat (digit k) true) := by
  rw [reduced k p,digit_reduced]
  rcases cases3 k with h|h|h <;> rw [h] <;> cases p <;> rfl

private theorem at_end (k : ℕ) (p : Bool) (r w : Cell) :
    code (scanning k p,none,r,w)=some (go (rewind (!p && decide (k%3=0)))) := by
  rw [reduced k p]
  rcases cases3 k with h|h|h <;> rw [h] <;> cases p <;> rfl

private theorem at_digit (k : ℕ) (b : Bool) (r w : Cell) :
    code (digit k,some b,r,w)=some (eat (scanning k true) b) := by
  rw [digit_reduced k,reduced k true]
  rcases cases3 k with h|h|h <;> rw [h] <;> rfl

private theorem no_digit (k : ℕ) (r w : Cell) :
    code (digit k,none,r,w)=some (go (rewind false)) := by
  rw [digit_reduced k]
  rcases cases3 k with h|h|h <;> rw [h] <;> rfl

private theorem scan (k : ℕ) (p : Bool) (x r stack out : Word) :
    Steps code (x.length+1) (frame (scanning k p) ⟨x,r,stack,out⟩)
      (frame (rewind (valid k p x)) ⟨[],r,x.reverse++stack,out⟩) := by
  induction x using Words.parse.induct generalizing k p stack with
  | case1=>exact .more (at_end k p ..) (.done _)
  | case2 xs ih=>
    apply Steps.more (at_false k p ..)
    change Steps code (xs.length+1) (frame (scanning (k+1) false) ⟨xs,r,false::stack,out⟩) _
    simpa only [valid,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using ih (k+1) false (false::stack)
  | case3=>exact .more (at_true k p ..) (.more (no_digit k ..) (.done _))
  | case4 b xs ih=>
    apply Steps.more (at_true k p ..)
    apply Steps.more (at_digit k b ..)
    change Steps code (xs.length+1) (frame (scanning k true) ⟨xs,r,b::true::stack,out⟩) _
    simpa only [valid,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using ih k true (b::true::stack)

private theorem restore (b : Bool) (stack x r out : Word) :
    Steps code (stack.length+1) (frame (rewind b) ⟨x,r,stack,out⟩)
      (frame (11 : State 11) ⟨stack.reverse++x,r,[b],out⟩) := by
  induction stack generalizing x with
  | nil=>cases b <;> exact .more rfl (.done _)
  | cons a as ih=>
    have st : code (rewind b,top x,top r,some a)=some ⟨rewind b,.push a,.keep,.pop,none⟩ := by cases b <;> rfl
    apply Steps.more st
    change Steps code (as.length+1) (frame (rewind b) ⟨a::x,r,as,out⟩) _
    simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using ih (a::x)

private theorem append_steps {a b u v z} (one : Steps code a u v) (two : Steps code b v z) :
    Steps code (a+b) u z := by
  induction one with
  | done=>simpa using two
  | more h _ ih=>rw [Nat.succ_add];exact .more h (ih two)

theorem native_check (x r out : Word) :
    Contract (fromStacks code) (4*(x.length+1)) ⟨x,r,[],out⟩
      ⟨x,r,[(FaceWire.decode x).val.isSome],out⟩ := by
  have one:=scan 0 false x r [] out
  have two:=restore (valid 0 false x) x.reverse [] r out
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at one two
  have both:=append_steps one two
  rw [valid_decode] at both
  convert of_steps code _ _ both (by rfl) using 1;omega

end MostLikelyDelaunay.CoinsReply
