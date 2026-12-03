-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.GraphScan
import MostLikelyDelaunay.ClassesEncoding

namespace MostLikelyDelaunay.GraphRecords
open WordMachine GraphScan Words
open ClassesEncoding GridSparseLabelBits

private def boundary (odd opened : Bool) : Fin 6 :=
  if opened then (if odd then 3 else 2) else (if odd then 1 else 0)
private def pending (odd : Bool) : Fin 6 := if odd then 5 else 4

private def move (q : Fin 6) (b : Bool) : Fin 6 :=
  match q.val with
  | 0 | 2 => if b then 4 else 1
  | 1 | 3 => if b then 5 else 0
  | 4=>2
  | _=>3

def pass : Pass 5 where
  move q b:=(move q b,none)
  finish q:=some (q==1)

def machine := GraphScan.machine pass

private theorem pushed (o a b : Bool) :
    move (boundary o a) b=if b then pending o else boundary (!o) false := by
  cases o <;> cases a <;> cases b <;> rfl

private theorem popped (o b : Bool) : move (pending o) b=boundary o true := by
  cases o <;> cases b <;> rfl

private def check (o a : Bool) : Word→Bool
  | []=>o && !a
  | false::xs=>check (!o) false xs
  | [true]=>false
  | true::_::xs=>check o true xs

private theorem scan_check (xs : Word) (o a : Bool) :
    scan pass (boundary o a) xs=[check o a xs] := by
  induction xs using Words.parse.induct generalizing o a with
  | case1=>cases o <;> cases a <;> rfl
  | case2 xs ih=>simp only [scan,pass,prepend,Option.elim,check,pushed,Bool.false_eq_true,ite_false];exact ih _ _
  | case3=>cases o <;> cases a <;> rfl
  | case4 b xs ih=>simp only [scan,pass,prepend,Option.elim,check,pushed,ite_true,popped];exact ih _ _

private def parity (odd : Bool) : List ℕ → Bool
  | []=>odd
  | _::xs=>parity (!odd) xs

private def test (odd opened : Bool) : Option (List ℕ) → Bool
  | none=>false
  | some []=>odd && !opened
  | some (_::ns)=>parity (!odd) ns

private theorem test_cons (o a : Bool) (n : ℕ) (ns : List ℕ) :
    test o a (some (n::ns))=test (!o) false (some ns) := by
  cases ns <;> simp [test,parity]

private theorem check_values (xs : Word) (o a : Bool) :
    check o a xs=test o a (parse xs) := by
  induction xs using Words.parse.induct generalizing o a with
  | case1=>rfl
  | case2 xs ih=>
    simp only [check,Words.parse,ih]
    cases h:parse xs with
    | none=>rfl
    | some ns=>exact (test_cons o a 0 ns).symm
  | case3=>rfl
  | case4 b xs ih=>
    simp only [check,Words.parse,ih]
    cases h:parse xs with
    | none=>rfl
    | some ns=>
      cases ns with
      | nil=>change (o && !true)=false;cases o <;> rfl
      | cons=>rfl

private theorem paired (ns : List ℕ) : parity true ns=(pairs ns).val.isSome := by
  induction ns using pairs.induct with
  | case1=>rfl
  | case2=>rfl
  | case3 a b ns ih=>
    simp only [parity,Bool.not_true,Bool.not_false,pairs,Option.isSome_map,ih]

def Record (w : Word) : Prop := ∃ k ns es,
  (Words.read w).val=some (k::ns) ∧ (pairs ns).val=some es

theorem execute_value (w r : Word) :
    (execute machine w r).val=[test false false (Words.read w).val] := by
  change (execute (GraphScan.machine pass) w r).val=_
  rw [execute_scan,show (0:Fin 6)=boundary false false by rfl,scan_check,check_values,
    Words.read_value]

theorem accepts_iff (w r : Word) : (execute machine w r).val=[true] ↔ Record w := by
  rw [execute_value]
  unfold Record
  cases h:(Words.read w).val with
  | none=>simp [test]
  | some ns=>
    cases ns with
    | nil=>simp [test]
    | cons k ns=>
      change [parity true ns]=[true] ↔ _
      rw [paired]
      constructor
      · intro h
        have e:=(List.cons.inj h).1
        obtain ⟨es,he⟩:=Option.isSome_iff_exists.mp e
        exact ⟨k,ns,es,rfl,he⟩
      · rintro ⟨a,v,es,e,he⟩
        obtain ⟨rfl,rfl⟩:=List.cons.inj (Option.some.inj e)
        rw [he];rfl

theorem rejected_default (w r : Word) (bad : (execute machine w r).val≠[true]) :
    (ClassesEncoding.decode w).val=([],1) := by
  have n:=fun h=>bad ((accepts_iff w r).2 h)
  unfold Record at n
  cases h:(Words.read w).val with
  | none=>simp [ClassesEncoding.decode,h,unpack]
  | some ns=>
    cases ns with
    | nil=>simp [ClassesEncoding.decode,h,unpack]
    | cons k ns=>
      cases e:(pairs ns).val with
      | none=>simp [ClassesEncoding.decode,h,unpack,e]
      | some es=>exact False.elim (n ⟨k,ns,es,h,e⟩)

theorem accepted_canonical (es : List GridEdgeListProducer.Arc) (k : ℕ) (r : Word) :
    (execute machine (ClassesEncoding.encode es k) r).val=[true] := by
  apply (accepts_iff _ _).2
  exact ⟨k,fields es,es,Words.read_encode _,pairs_fields _⟩

end MostLikelyDelaunay.GraphRecords
