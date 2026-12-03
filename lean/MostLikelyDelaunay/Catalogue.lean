-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SyntaxFilter
import MostLikelyDelaunay.EmptyMachine

namespace MostLikelyDelaunay.Catalogue
open WordMachine Stacks TMTable TMCall TMBranch

inductive Table where
  | leaf (v : Word)
  | node (blank : Word) (zero one : Table)

def walk : Table→Word→Word
  | .leaf v,_=>v
  | .node v _ _,[]=>v
  | .node _ lo _,false::xs=>walk lo xs
  | .node _ _ hi,true::xs=>walk hi xs

private def pop : Code 1 := fun (q,_,_,_)=>if q=0 then some ⟨1,.pop,.keep,.keep,none⟩ else none
private theorem popped (b : Bool) (x r o : Word) : Contract (fromStacks pop) 2
    ⟨b::x,r,[],o⟩ ⟨x,r,[],o⟩ := of_steps pop (n:=1) (i:=1) _ _
      (.more (i:=⟨1,.pop,.keep,.keep,none⟩) rfl (.done _)) rfl

private def empty (s : Heads) := s.1.isNone
private def high (s : Heads) := s.1==some true

def program : Table→Routine
  | .leaf v=>EmptyMachine.literal v
  | .node v a b=>choose empty (EmptyMachine.literal v)
     (choose high (seq (fromStacks pop) (program b)) (seq (fromStacks pop) (program a)))

def cap : Table→ℕ
  | .leaf v=>3*v.length
  | .node v a b=>max (3*v.length) (max (cap a) (cap b))+5

private theorem path (t : Table) (x r o : Word) : ∃ y n,n≤cap t ∧
    Contract (program t) n ⟨x,r,[],o⟩ ⟨y,r,[],(walk t x).reverse++o⟩ := by
  induction t generalizing x with
  | leaf v=>exact ⟨x,_,le_rfl,EmptyMachine.emit_all v x r o⟩
  | node v lo hi a b=>
    cases x with
    | nil=>
      refine ⟨[],_,?_,choose_true empty _ _ (by rfl) (EmptyMachine.emit_all v [] r o)⟩
      simp only [cap];omega
    | cons bit xs=>
      cases bit with
      | false=>
        obtain ⟨y,n,h,z⟩:=a xs
        have p:=(popped false xs r o).seq z
        refine ⟨y,_,?_,choose_false empty _ _ (by rfl) (choose_false high _ _ (by rfl) p)⟩
        simp only [cap];omega
      | true=>
        obtain ⟨y,n,h,z⟩:=b xs
        have p:=(popped true xs r o).seq z
        refine ⟨y,_,?_,choose_false empty _ _ (by rfl) (choose_true high _ _ (by rfl) p)⟩
        simp only [cap];omega

def machine (t : Table) := compile (program t).control (cap t+0)

theorem exact_table (t : Table) (x r : Word) : (execute (machine t) x r).val=walk t x := by
  obtain ⟨y,n,hn,run⟩:=path t x r []
  obtain ⟨z,route,halt,rep⟩:=run (start (machine t) x r) rfl
    ⟨StackTape.load_rep _,StackTape.load_rep _,StackTape.load_rep _,rfl⟩
  have eq:=TMLink.execute_bounded _ (cap t) 0 _ _ route halt (by simpa using hn)
  exact eq.trans (by rw [rep.2.2.2];simp)

def generate (f : Word→Word) : ℕ→Word→Table
  | 0,w=>.leaf (f w.reverse)
  | k+1,w=>.node (f w.reverse) (generate f k (false::w)) (generate f k (true::w))

theorem evaluates (f : Word→Word) (k : ℕ) (w x : Word) :
    walk (generate f k w) x=f (w.reverse++x.take k) := by
  induction k generalizing w x with
  | zero=>simp [generate,walk]
  | succ k ih=>cases x with
    | nil=>simp [generate,walk]
    | cons b xs=>cases b <;> simp [generate,walk,ih,List.append_assoc]

def target (F : SingleSchedule.Constants) (d : ℕ) (es : List GridEdgeListProducer.Arc) :=
  QueryWriter.coordList (RepeatedConstruction.prepare F d es).val.1

def body (F : SingleSchedule.Constants) (d : ℕ) (x : Word) :=
  target F d (ClassesEncoding.decode (false::x)).val.1

def prepared (F : SingleSchedule.Constants) (d k : ℕ) :=
  Compose.machine SyntaxFilter.machine (machine (generate (body F d) k []))

theorem exact_coordinates (F : SingleSchedule.Constants) (d k : ℕ) (w : Word)
    (short : (Words.encode (GridSparseLabelBits.fields (ClassesEncoding.decode w).val.1)).length≤k) :
    (execute (prepared F d k) w []).val=target F d (ClassesEncoding.decode w).val.1 := by
  rw [prepared,Compose.exact_result,SyntaxFilter.endpoints,exact_table,evaluates,
    List.take_of_length_le short,List.reverse_nil,List.nil_append]
  let es:=(ClassesEncoding.decode w).val.1
  change target F d (ClassesEncoding.decode (ClassesEncoding.encode es 0)).val.1=_
  rw [ClassesEncoding.round_trip]

theorem polynomial_coordinates (F : SingleSchedule.Constants) (d k : ℕ) :
    ∃ m : Machine,∃ C e : ℕ,∀ w : Word,
      (Words.encode (GridSparseLabelBits.fields (ClassesEncoding.decode w).val.1)).length≤k →
      (execute m w []).val=target F d (ClassesEncoding.decode w).val.1 ∧
      (execute m w []).val.length+(execute m w []).cost≤C*(w.length+1)^e := by
  obtain ⟨C,e,h⟩:=WordMachine.cost (prepared F d k)
  exact ⟨prepared F d k,C,e,fun w hs=>⟨exact_coordinates F d k w hs,by simpa using h w []⟩⟩

end MostLikelyDelaunay.Catalogue
