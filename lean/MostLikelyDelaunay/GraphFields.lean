-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.GraphScan
import MostLikelyDelaunay.ClassesEncoding

namespace MostLikelyDelaunay.GraphFields
open WordMachine GraphScan Words GridSparseLabelBits

def split : Word→Word×Word
  | []=>([],[])
  | false::xs=>([false],xs)
  | [true]=>([true],[])
  | true::b::xs=>let z:=split xs; (true::b::z.1,z.2)

theorem join (xs : Word) : (split xs).1++(split xs).2=xs := by
  induction xs using parse.induct with
  | case1=>rfl
  | case2=>rfl
  | case3=>rfl
  | case4 b xs ih=>simp [split,ih]

private def outputBit (keep b : Bool) : Option Bool := if keep then some b else none

def pass (header : Bool) : Pass 2 where
  move q b:=match q.val with
    | 0 => (if b then 1 else 2,outputBit header b)
    | 1 => (0,outputBit header b)
    | _ => (2,outputBit (!header) b)
  finish _:=none

def machine (header : Bool) := GraphScan.machine (pass header)

private theorem tail (h : Bool) (xs : Word) : scan (pass h) 2 xs=if h then [] else xs := by
  induction xs with
  | nil=>cases h <;> rfl
  | cons b xs ih=>
    cases h with
    | false=>exact congrArg (b::·) ih
    | true=>exact ih

private theorem first (h : Bool) (xs : Word) :
    scan (pass h) 0 xs=if h then (split xs).1 else (split xs).2 := by
  induction xs using parse.induct with
  | case1=>cases h <;> rfl
  | case2 xs=>
    cases h with
    | false=>exact tail false xs
    | true=>exact congrArg (false::·) (tail true xs)
  | case3=>cases h <;> rfl
  | case4 b xs ih=>cases h <;> simpa [scan,pass,outputBit,prepend,split] using ih

theorem execute_split (h : Bool) (xs r : Word) :
    (execute (machine h) xs r).val=if h then (split xs).1 else (split xs).2 := by
  exact (execute_scan _ _ _).trans (first h xs)

private theorem digits_split (xs w : Word) :
    split (xs.flatMap (fun b=>[true,b]) ++ false::w)=(xs.flatMap (fun b=>[true,b])++[false],w) := by
  induction xs with
  | nil=>rfl
  | cons b xs ih=>simp [split,ih]

theorem canonical (k : ℕ) (es : List GridEdgeListProducer.Arc) (r : Word) :
    (execute (machine true) (ClassesEncoding.encode es k) r).val=Words.encode [k] ∧
    (execute (machine false) (ClassesEncoding.encode es k) r).val=Words.encode (fields es) := by
  have sep:=digits_split k.bits (Words.encode (fields es))
  change split (ClassesEncoding.encode es k)=(Words.encode [k],Words.encode (fields es)) at sep
  simp only [execute_split,sep,ite_true,Bool.false_eq_true,ite_false,and_self]

theorem values (xs : Word) (k : ℕ) (ns : List ℕ) (r : Word)
    (h : (Words.read xs).val=some (k::ns)) :
    (Words.read (execute (machine true) xs r).val).val=some [k] ∧
    (Words.read (execute (machine false) xs r).val).val=some ns := by
  simp only [Words.read_value,execute_split,ite_true,Bool.false_eq_true,ite_false] at *
  induction xs using parse.induct generalizing k ns with
  | case1=>simp [parse] at h
  | case2 xs=>
    cases e:parse xs with
    | none=>simp [parse,e] at h
    | some v=>
      simp [parse,e] at h
      obtain ⟨rfl,rfl⟩:=h
      exact ⟨rfl,e⟩
  | case3=>simp [parse] at h
  | case4 b xs ih=>
    cases e:parse xs with
    | none=>
      rw [parse,e] at h
      change none=some (k::ns) at h
      contradiction
    | some vs=>
      cases vs with
      | nil=>
        rw [parse,e] at h
        change none=some (k::ns) at h
        contradiction
      | cons n vs=>
        have tag : parse (true::b::xs)=some (Nat.bit b n::vs) := by rw [parse,e];rfl
        rw [tag] at h
        obtain ⟨rfl,rfl⟩:=List.cons.inj (Option.some.inj h)
        obtain ⟨one,more⟩:=ih _ _ e
        refine ⟨?_,more⟩
        change parse (true::b::(split xs).1)=_
        rw [parse,one];rfl

end MostLikelyDelaunay.GraphFields
