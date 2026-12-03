-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.TMRegisterScan
import MostLikelyDelaunay.Words

namespace MostLikelyDelaunay.GraphSearch
open WordMachine TMTable Stacks StackTape
open TMRegisterScan (record bank)

private def tag (ok : Bool) : State 7 := if ok then 1 else 2
private def data (ok : Bool) : State 7 := if ok then 3 else 4
private def undo (ok : Bool) : State 7 := if ok then 5 else 6
private def next (q : State 7) : Instruction 7 := ⟨q,.keep,.keep,.keep,none⟩
private def result (v : Bool) : Instruction 7 := ⟨7,.keep,.keep,.keep,some v⟩
private def consume (q : State 7) : Instruction 7 := ⟨q,.keep,.pop,.keep,none⟩
private def stash (q : State 7) (b : Bool) : Instruction 7 := ⟨q,.pop,.pop,.push b,none⟩
private def unstash (q : State 7) (b : Bool) : Instruction 7 := ⟨q,.push b,.keep,.pop,none⟩

private def atTag (ok : Bool) (x r : Cell) : Option (Instruction 7) := do
  let b ← r
  return if b then consume (data ok) else consume (undo (ok && x.isNone))

private def atData (ok : Bool) (x r : Cell) : Option (Instruction 7) := do
  let b ← r
  return match x with
    | some a => stash (tag (ok && (a==b))) a
    | none=>consume (tag false)

private def atUndo (ok : Bool) (w : Cell) : Instruction 7 :=
  match w with
  | some b=>unstash (undo ok) b
  | none=>if ok then result true else next 0

def code : Stacks.Code 7 := fun (q,x,r,w)=>
  match q.val with
  | 0=>some (if r.isNone then result false else next (tag true))
  | 1=>atTag true x r
  | 2=>atTag false x r
  | 3=>atData true x r
  | 4=>atData false x r
  | 5=>some (atUndo true w)
  | 6=>some (atUndo false w)
  | _=>none

private def f (q : State 7) (x r w o : Word) : Frame 7 := ⟨q,x,r,w,o⟩
private def last (ok : Bool) (x r o : Word) : Frame 7 :=
  if ok then f 7 x r [] (true::o) else f 0 x r [] o

private theorem chain {a b : ℕ} {x y z : Frame 7}
    (p : Steps code a x y) (q : Steps code b y z) : Steps code (a+b) x z := by
  induction p with
  | done=>simpa using q
  | more h _ ih=>rw [Nat.succ_add];exact .more h (ih q)

private theorem restore (w x r o : Word) (ok : Bool) :
    Steps code (w.length+1) (f (undo ok) x r w o) (last ok (w.reverse++x) r o) := by
  induction w generalizing x with
  | nil=>cases ok <;> exact .more rfl (.done _)
  | cons b bs ih=>
    have h : code (frameKey (f (undo ok) x r (b::bs) o))=some (unstash (undo ok) b) := by cases ok <;> rfl
    have go:=Steps.more h (ih (b::x))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using go

private theorem trial (v x w r o : Word) (ok : Bool) :
    ∃ n,n≤3*v.length+w.length+2 ∧ Steps code n (f (tag ok) x (record v++r) w o)
      (last (ok && (x==v)) (w.reverse++x) r o) := by
  induction v generalizing x w ok with
  | nil=>
    refine ⟨w.length+2,by simp,?_⟩
    have h : code (frameKey (f (tag ok) x (record []++r) w o))=some (consume (undo (ok && (x==[])))) := by
      cases x <;> cases ok <;> rfl
    exact .more h (restore w x r o _)
  | cons b bs ih=>
    have tagStep : code (frameKey (f (tag ok) x (record (b::bs)++r) w o))=some (consume (data ok)) := by cases ok <;> rfl
    cases x with
    | nil=>
      obtain ⟨n,le,run⟩:=ih [] w false
      refine ⟨n+2,by simp only [List.length_cons];omega,.more tagStep ?_⟩
      have h : code (frameKey (f (data ok) [] (b::(record bs++r)) w o))=some (consume (tag false)) := by cases ok <;> rfl
      apply Steps.more h
      change Steps code n (f (tag false) [] (record bs++r) w o) (last (ok && false) (w.reverse++[]) r o)
      simpa only [Bool.false_and,Bool.and_false] using run
    | cons a xs=>
      obtain ⟨n,le,run⟩:=ih xs (a::w) (ok && (a==b))
      refine ⟨n+2,by simp only [List.length_cons] at le ⊢;omega,.more tagStep ?_⟩
      have h : code (frameKey (f (data ok) (a::xs) (b::(record bs++r)) w o))=some (stash (tag (ok && (a==b))) a) := by cases ok <;> rfl
      apply Steps.more h
      change Steps code n (f (tag (ok && (a==b))) xs (record bs++r) (a::w) o)
        (last (ok && ((a::xs)==(b::bs))) (w.reverse++(a::xs)) r o)
      simpa only [List.cons_beq_cons,Bool.and_assoc,List.reverse_cons,List.append_assoc,List.singleton_append] using run

private theorem record_length (v : Word) : (record v).length=2*v.length+1 := by
  induction v with
  | nil=>rfl
  | cons b v ih=>simp [record,ih];omega

private theorem seek (vs : List Word) (x o : Word) :
    ∃ n z,n≤3*(bank vs).length+1 ∧ Steps code n (f 0 x (bank vs) [] o) z ∧
      z.state=7 ∧ z.outRev=(vs.contains x)::o := by
  induction vs with
  | nil=>exact ⟨1,_,by decide,.more rfl (.done _),rfl,rfl⟩
  | cons v vs ih=>
    let pre:=f 0 x (bank (v::vs)) [] o
    have first : code (frameKey pre)=some (next (tag true)) := by cases v <;> rfl
    obtain ⟨t,dt,p⟩:=trial v x [] (bank vs) o true
    have all:=Steps.more (g:=code) (f:=pre) first p
    have sz : (bank (v::vs)).length=2*v.length+1+(bank vs).length := by
      change (record v++bank vs).length=_
      rw [List.length_append,record_length]
    by_cases hit : x=v
    · subst v
      refine ⟨t+1,_,by simp only [List.length_nil] at dt;omega,all,?_,?_⟩
      · simp [last,f]
      · simp [last,f]
    · have bad : (x==v)=false:=beq_eq_false_iff_ne.mpr hit
      simp only [Bool.true_and,bad,last,Bool.false_eq_true,ite_false,List.reverse_nil,List.nil_append] at all
      obtain ⟨n,z,dn,path,stop,ans⟩:=ih
      refine ⟨t+1+n,z,by simp only [List.length_nil] at dt;omega,chain all path,stop,?_⟩
      simpa [List.contains_cons,hit,Ne.symm hit] using ans

def machine := compile (control code) 3

theorem execute_membership (vs : List Word) (x : Word) :
    (execute machine x (bank vs)).val=[vs.contains x] := by
  obtain ⟨n,z,dn,run,stop,ans⟩:=seek vs x []
  have halt : code (frameKey z)=none := by simp [code,frameKey,stop]
  have budget : 2*n≤(x.length+(bank vs).length+2)^3 := by
    generalize (bank vs).length=b at *
    generalize x.length=a
    nlinarith only [dn,Nat.zero_le (a^3),Nat.zero_le (a^2),Nat.zero_le a,Nat.zero_le (b^2),
      Nat.zero_le (b^3),Nat.zero_le b,Nat.zero_le (a*b),Nat.zero_le (a^2*b),Nat.zero_le (b^2*a)]
  exact (execute_stack code 3 x _ run halt budget).trans (by rw [ans];rfl)

private theorem record_digits (bs : Word) : record bs=bs.flatMap (fun b=>[true,b])++[false] := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>simp [record,ih]

theorem bank_bits (vs : List ℕ) : bank (vs.map Nat.bits)=Words.encode vs := by
  induction vs with
  | nil=>rfl
  | cons v vs ih=>
    change record v.bits++bank (vs.map Nat.bits)=_
    rw [record_digits,ih,List.append_assoc]
    rfl

theorem execute_names (vs : List ℕ) (v : ℕ) :
    (execute machine v.bits (Words.encode vs)).val=[decide (v∈vs)] := by
  have hit : (vs.map Nat.bits).contains v.bits=decide (v∈vs) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,List.mem_map,decide_eq_true_eq]
    constructor
    · rintro ⟨a,ha,eq⟩
      have eqn:=congrArg (List.foldr Nat.bit 0) eq
      have read (n:ℕ) : n.bits.foldr Nat.bit 0=n := by
        induction n using Nat.binaryRec' with
        | zero=>rfl
        | bit b n nz ih=>simp [Nat.bits_append_bit n b nz,ih]
      rw [read,read] at eqn
      exact eqn ▸ ha
    · intro h;exact ⟨v,h,rfl⟩
  rw [←bank_bits,execute_membership,hit]

theorem agrees_with_seek (v : ℕ) (ns : List ℕ) (budget : ℕ) (fits : v.bits.length≤budget) :
    (execute machine v.bits (Words.encode ns)).val=[(GridSparseLabelBits.seek budget v ns).val.2] := by
  rw [execute_names,(GridSparseLabelBits.seek_spec budget v fits ns).1]

end MostLikelyDelaunay.GraphSearch
