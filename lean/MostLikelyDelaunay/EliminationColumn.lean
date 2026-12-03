-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.EliminationRows
import MostLikelyDelaunay.Bootstrap

namespace MostLikelyDelaunay.EliminationColumn
open WordMachine Stacks TMTable StackTape PlaneEmbeddingXor
open TMRegisterScan (record bank)
open EliminationRows (wire)

private def pop (q : State 6) (out : Cell := none) : Instruction 6 :=
  ⟨q,.pop,.keep,.keep,out⟩
private def addBit (a b : Bool) : Instruction 6 := ⟨4,.pop,.pop,.push b,some (xor b a)⟩
private def back (b : Bool) : Instruction 6 := ⟨6,.keep,.push b,.pop,none⟩
private def turn : Instruction 6 := ⟨0,.keep,.keep,.keep,none⟩

def code : Code 6 := fun (q,x,r,w)=>
  match q.val with
  | 0=>x.map (fun _=>pop 1)
  | 1=>x.map (fun a=>pop (if a then 4 else 2))
  | 2=>x.map (fun t=>pop (if t then 3 else 0) (some t))
  | 3=>x.map (fun a=>pop 2 (some a))
  | 4=>x.map (fun t=>pop (if t then 5 else 6) (some t))
  | 5=>do let a ← x;let b ← r;return addBit a b
  | _=>some (w.elim turn back)

private def f (q : State 6) (x r w o : Word) : Frame 6 := ⟨q,x,r,w,o⟩

private theorem copy (v x r o : Word) : Steps code (2*v.length+1)
    (f 2 (record v++x) r [] o) (f 0 x r [] ((record v).reverse++o)) := by
  induction v generalizing o with
  | nil=>exact .more (i:=pop 0 (some false)) rfl (.done _)
  | cons b bs ih=>
    have p:=Steps.more (g:=code) (f:=f 2 (record (b::bs)++x) r [] o) (i:=pop 3 (some true)) rfl
      (Steps.more (i:=pop 2 (some b)) rfl (ih (b::true::o)))
    convert p using 1;simp [record,List.append_assoc]

private theorem add (v p x r w o : Word) (h : v.length=p.length) : Steps code (2*v.length+1)
    (f 4 (record v++x) (p++r) w o)
    (f 6 x r (p.reverse++w) ((record (List.zipWith xor p v)).reverse++o)) := by
  induction v generalizing p w o with
  | nil=>
    have nil:=List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst p;exact .more (i:=pop 6 (some false)) rfl (.done _)
  | cons b bs ih=>
    cases p with
    | nil=>simp at h
    | cons a as=>
      have c:=Steps.more (g:=code) (f:=f 4 (record (b::bs)++x) ((a::as)++r) w o)
        (i:=pop 5 (some true)) rfl (Steps.more (i:=addBit b a) rfl
        (ih as (a::w) (xor a b::true::o) (by simpa using h)))
      convert c using 1;simp [record,List.append_assoc]

private theorem restore (x p w o : Word) : Steps code (w.length+1)
    (f 6 x p w o) (f 0 x (w.reverse++p) [] o) := by
  induction w generalizing p with
  | nil=>exact .more (i:=turn) rfl (.done _)
  | cons a as ih=>
    have z:=Steps.more (g:=code) (f:=f 6 x p (a::as) o) (i:=back a) rfl (ih (a::p))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using z

private theorem chain {n m : ℕ} {a b c : Frame 6}
    (first : Steps code n a b) (next : Steps code m b c) : Steps code (n+m) a c := by
  induction first with
  | done=>simpa using next
  | more h _ ih=>rw [Nat.succ_add];exact .more h (ih next)

private theorem sum_wire (n : ℕ) (p q : Row n) :
    List.zipWith xor (wire n p) (wire n q)=wire n (plus n p q) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [wire,plus,ih]

private theorem row (n : ℕ) (p : Row n) (z : Row (n+1)) (x o : Word) :
    ∃ t,t≤3*(n+3) ∧ Steps code t
      (f 0 (record (wire (n+1) z)++x) (wire n p) [] o)
      (f 0 x (wire n p) [] ((record (wire n (clear n p z))).reverse++o)) := by
  obtain ⟨lead,q⟩:=z
  cases lead with
  | false=>
    have go:=Steps.more (g:=code) (f:=f 0 (record (wire (n+1) (false,q))++x) (wire n p) [] o)
      (i:=pop 1) rfl (Steps.more (i:=pop 2) rfl (copy (wire n q) x (wire n p) o))
    exact ⟨_,by rw [EliminationRows.wire_length];omega,go⟩
  | true=>
    have c:=add (wire n q) (wire n p) x [] [] o (by simp)
    simp only [List.append_nil,sum_wire] at c
    have b:=restore x [] (wire n p).reverse ((record (wire n (plus n p q))).reverse++o)
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at b
    have go:=Steps.more (g:=code) (f:=f 0 (record (wire (n+1) (true,q))++x) (wire n p) [] o)
      (i:=pop 1) rfl (Steps.more (i:=pop 4) rfl (chain c b))
    exact ⟨_,by simp only [EliminationRows.wire_length];omega,go⟩

def matrix (n : ℕ) (rs : List (Row n)) := bank (rs.map (wire n))

theorem column_steps (n : ℕ) (p : Row n) (rs : List (Row (n+1))) (o : Word) :
    ∃ t,t≤2*(matrix (n+1) rs).length ∧ Steps code t
      (f 0 (matrix (n+1) rs) (wire n p) [] o)
      (f 0 [] (wire n p) [] ((matrix n (rs.map (clear n p))).reverse++o)) := by
  induction rs generalizing o with
  | nil=>exact ⟨0,Nat.zero_le _,.done _⟩
  | cons q rs ih=>
    obtain ⟨t,d,step⟩:=row n p q (matrix (n+1) rs) o
    obtain ⟨u,b,rest⟩:=ih ((record (wire n (clear n p q))).reverse++o)
    have a:=chain step rest
    have len : (matrix (n+1) (q::rs)).length=2*(n+2)+1+(matrix (n+1) rs).length := by
      change (record (wire (n+1) q)++matrix (n+1) rs).length=_;rw [List.length_append,Bootstrap.record_size,EliminationRows.wire_length]
    refine ⟨t+u,by omega,?_⟩
    simpa [matrix,bank,List.append_assoc] using a

def machine := compile (control code) 2

theorem exact_column (n : ℕ) (p : Row n) (rs : List (Row (n+1))) :
    (execute machine (matrix (n+1) rs) (wire n p)).val=matrix n (rs.map (clear n p)) := by
  obtain ⟨t,d,path⟩:=column_steps n p rs []
  have h : 2*t≤((matrix (n+1) rs).length+(wire n p).length+2)^2 := by
    generalize (matrix (n+1) rs).length=a at *
    generalize (wire n p).length=b
    nlinarith only [d,Nat.zero_le (a^2),Nat.zero_le (b^2),Nat.zero_le (a*b),Nat.zero_le b]
  have stop : code (frameKey (f 0 [] (wire n p) [] ((matrix n (rs.map (clear n p))).reverse++[])))=none := rfl
  simpa [machine,f] using execute_stack code 2 _ _ path stop h

end MostLikelyDelaunay.EliminationColumn
