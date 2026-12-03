-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.FrontBatch
import MostLikelyDelaunay.ForestWalk

namespace MostLikelyDelaunay.ForestInputTape
open WordMachine Stacks TMTable CompileUnary
open TMRegisterScan (record)
open ForestWalk (tape)
open ForestWalkCore (edge)
open CompilePair (pairWord)
open GridEdgeListProducer

private def code : Stacks.Code 6 := fun (q,x,_,_) =>
  match q.val with
  | 0 => x.map (fun b=>⟨if b then 1 else 4,.pop,.keep,.keep,some true⟩)
  | 1 => some ⟨2,.keep,.keep,.keep,some true⟩
  | 2 => some ⟨3,.keep,.keep,.keep,some true⟩
  | 3 => some ⟨0,.keep,.keep,.keep,some true⟩
  | 4 => some ⟨5,.keep,.keep,.keep,some false⟩
  | 5 => x.map (fun b=>⟨if b then 6 else 0,.pop,.keep,.keep,some b⟩)
  | _ => some ⟨5,.keep,.keep,.keep,some true⟩

private def F (q : State 6) (x o : Word) : Frame 6 := ⟨q,x,[],[],o⟩
private def A : ℕ→Word
  | 0=>[true,false]
  | n+1=>true::true::true::true::A n
private def B : ℕ→Word
  | 0=>[false]
  | n+1=>true::true::B n

private theorem first (a : ℕ) (s o : Word) : Steps code (4*a+2)
    (F 0 (tally a++false::s) o) (F 5 s ((A a).reverse++o)) := by
  induction a generalizing o with
  | zero=>exact .more (i:=⟨4,.pop,.keep,.keep,some true⟩) rfl (.more
    (i:=⟨5,.keep,.keep,.keep,some false⟩) rfl (.done _))
  | succ n ih=>
    have h:=Steps.more (g:=code) (f:=F 0 (tally (n+1)++false::s) o)
      (i:=⟨1,.pop,.keep,.keep,some true⟩) rfl
      (.more (i:=⟨2,.keep,.keep,.keep,some true⟩) rfl
      (.more (i:=⟨3,.keep,.keep,.keep,some true⟩) rfl
      (.more (i:=⟨0,.keep,.keep,.keep,some true⟩) rfl (ih (true::true::true::true::o)))))
    simpa [A,List.append_assoc,Nat.mul_add] using h

private theorem second (b : ℕ) (s o : Word) : Steps code (2*b+1)
    (F 5 (tally b++false::s) o) (F 0 s ((B b).reverse++o)) := by
  induction b generalizing o with
  | zero=>exact .more (i:=⟨0,.pop,.keep,.keep,some false⟩) rfl (.done _)
  | succ n ih=>
    have h:=Steps.more (g:=code) (f:=F 5 (tally (n+1)++false::s) o)
      (i:=⟨6,.pop,.keep,.keep,some true⟩) rfl
      (.more (i:=⟨5,.keep,.keep,.keep,some true⟩) rfl (ih (true::true::o)))
    simpa [B,List.append_assoc,Nat.mul_add] using h

private theorem breps (v : ℕ) : B v=record (tally v) := by
  induction v with | zero=>rfl | succ v h=>exact congrArg (true::true::·) h

private theorem form (a b : ℕ) : A a++B b=record (pairWord (tally a) (tally b)) := by
  induction a with
  | zero=>exact congrArg (true::false::·) (breps b)
  | succ n ih=>exact congrArg (true::true::true::true::·) ih

def input (es : List Arc) := FrontBatch.unaryBank (GridSparseLabelBits.fields es)

private theorem one (a b : ℕ) (es : List Arc) :
    input ((a,b)::es)=tally a++false::(tally b++false::input es) := by
  simp [input,FrontBatch.unaryBank,GridSparseLabelBits.fields,tally]

private theorem chain {i j : ℕ} {a b c : Frame 6} (p : Steps code i a b) (q : Steps code j b c) : Steps code (j+i) a c := by
  induction p with
  | done=>exact q
  | more h _ ih=>exact .more h (ih q)

private theorem scan (es : List Arc) (o : Word) :
    ∃ t, t≤4*(input es).length ∧ Steps code t (F 0 (input es) o)
      (F 0 [] ((tape tally es).reverse++o)) := by
  induction es generalizing o with
  | nil=>exact ⟨0,by simp,.done _⟩
  | cons e es ih=>
    rcases e with ⟨a,b⟩
    let ba:=tally b++false::input es
    let o1:=(A a).reverse++o
    let o2:=(B b).reverse++o1
    have readA:=first a ba o
    have readB:=second b (input es) o1
    obtain ⟨t,tc,run⟩:=ih o2
    refine ⟨(4*a+2)+(2*b+1)+t,?_,?_⟩
    · exact (show (4*a+2)+(2*b+1)+t≤4*(input ((a,b)::es)).length by
        rw [one];simp only [List.length_append,List.length_cons,tally,List.length_replicate];omega)
    · have all:=chain readA (chain readB run)
      rw [one]
      change Steps code _ (F 0 (tally a++false::ba) o) (F 0 [] ((record (pairWord (tally a) (tally b))++tape tally es).reverse++o))
      rw [←form]
      simpa only [o1,o2,List.reverse_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using all

def machine := compile (control code) 4

theorem exact_tape (es : List Arc) : (execute machine (input es) []).val=tape tally es := by
  obtain ⟨t,bound,run⟩:=scan es []
  rw [List.append_nil] at run
  apply Eq.trans (execute_stack code 4 (input es) [] run rfl ?_)
  · exact List.reverse_reverse _
  · simp only [List.length_nil,Nat.add_zero]
    nlinarith only [bound,Nat.zero_le ((input es).length^2),Nat.zero_le ((input es).length^3),
      Nat.zero_le ((input es).length^4)]

end MostLikelyDelaunay.ForestInputTape
