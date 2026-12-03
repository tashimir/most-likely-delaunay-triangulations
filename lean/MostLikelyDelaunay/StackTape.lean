-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.WordMachine

namespace MostLikelyDelaunay.StackTape
open WordMachine

def blank (xs : List Cell) := ∀ a∈xs,a=none
def top (xs : Word) : Cell := xs.head?

def Represents (t : Tape) (xs : Word) : Prop :=
  blank t.leftRev ∧ ∃ trail,blank trail ∧ t.head::t.right=xs.map some++trail

theorem load_rep (xs : Word) : Represents (Tape.load xs) xs := by
  cases xs with
  | nil=>exact ⟨by simp [Tape.load,blank], [none],by simp [blank],rfl⟩
  | cons b bs=>exact ⟨by simp [Tape.load,blank],[],by simp [blank],by simp [Tape.load]⟩

theorem head_eq {t : Tape} {xs : Word} (h : Represents t xs) : t.head=top xs := by
  obtain ⟨_,trail,all,eq⟩:=h
  cases xs with
  | nil=>simp only [List.map_nil,List.nil_append] at eq
         exact all _ (eq ▸ List.mem_cons_self)
  | cons b bs=>exact (List.cons.inj eq).1

theorem stay (t : Tape) : t.update t.head .stay=t := by cases t;rfl

theorem push {t : Tape} {xs : Word} (h : Represents t xs) (b : Bool) :
    Represents ((t.update t.head .left).update (some b) .stay) (b::xs) := by
  obtain ⟨left,head,right⟩:=t
  obtain ⟨clear,trail,bt,eq⟩:=h
  cases left with
  | nil=>exact ⟨by simp [blank,Tape.update],trail,bt,congrArg (some b::·) eq⟩
  | cons a left=>
    exact ⟨fun z hz=>clear z (List.mem_cons_of_mem _ hz),trail,bt,congrArg (some b::·) eq⟩

private theorem blank_tail {xs : List Cell} {b : Cell} (h : blank (b::xs)) : blank xs :=
  fun z m=>h z (List.mem_cons_of_mem b m)

theorem pop {t : Tape} {b : Bool} {xs : Word} (h : Represents t (b::xs)) :
    Represents (t.update none .right) xs := by
  obtain ⟨left,head,right⟩:=t
  obtain ⟨clear,trail,bt,eq⟩:=h
  have eqr:= (List.cons.inj eq).2
  have bl : blank (none::left) := by simpa [blank] using clear
  cases right with
  | nil=>
    change []=xs.map some++trail at eqr
    have hx : xs=[] := by
      cases xs with
      | nil=>rfl
      | cons a as=>simp at eqr
    subst xs
    exact ⟨bl,[none],by simp [blank],rfl⟩
  | cons a right=>exact ⟨bl,trail,bt,eqr⟩

inductive Op where
  | keep | pop | push (b : Bool)
  deriving DecidableEq, Inhabited

def Op.apply : Op→Word→Word
  | .keep,bs=>bs
  | .pop,bs=>bs.tail
  | .push b,bs=>b::bs

def first (old : Cell) : Op→Edit
  | .keep=>⟨old,.stay⟩
  | .pop=>if old.isSome then ⟨none,.right⟩ else ⟨old,.stay⟩
  | .push _=>⟨old,.left⟩

def pending : Op→Cell
  | .push b=>some b
  | _=>none

def finish (now marker : Cell) : Edit := ⟨marker.or now,.stay⟩

def applyEdit (t : Tape) (e : Edit) := t.update e.write e.move

theorem two_steps (t : Tape) (xs : Word) (rep : Represents t xs) (op : Op) :
    let t' := applyEdit t (first t.head op)
    Represents (applyEdit t' (finish t'.head (pending op))) (op.apply xs) := by
  have hd:=head_eq rep
  cases op with
  | keep=>simpa only [first,pending,finish,Option.none_or,applyEdit,stay,Op.apply] using rep
  | push b=>exact push rep b
  | pop=>
    cases xs with
    | nil=>
      simp only [top,List.head?_nil] at hd
      simp only [first,hd,Option.isSome_none,ite_false,Bool.false_eq_true,pending,finish,Option.none_or,applyEdit,stay,Op.apply,List.tail_nil]
      simpa only [←hd,stay] using rep
    | cons b bs=>
      change t.head=some b at hd
      simp only [first,hd,Option.isSome_some,ite_true,pending,finish,Option.none_or,applyEdit,stay,Op.apply,List.tail_cons]
      exact pop rep

end MostLikelyDelaunay.StackTape
