-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.CoinsTrim

namespace MostLikelyDelaunay.CoinsObservable
open WordMachine CoinsTrim

def peek : List Cell → ℕ → Cell
  | [],_=>none
  | c::_,0=>c
  | _::cs,n+1=>peek cs n

def sameCells (xs ys : List Cell) := ∀ i,peek xs i=peek ys i

structure SameTape (s t : Tape) : Prop where
  left : sameCells s.leftRev t.leftRev
  head : s.head=t.head
  right : sameCells s.right t.right

theorem same_refl (s : Tape) : SameTape s s := ⟨fun _=>rfl,rfl,fun _=>rfl⟩

private theorem cons_same {xs ys : List Cell} (h : sameCells xs ys) (v : Cell) :
    sameCells (v::xs) (v::ys) := by rintro (_|n);exact rfl;exact h n

private theorem peek_tail (xs : List Cell) (n : ℕ) : peek xs.tail n=peek xs (n+1) := by
  cases xs <;> rfl

private theorem tail_same {xs ys : List Cell} (h : sameCells xs ys) : sameCells xs.tail ys.tail := by
  intro n
  rw [peek_tail,peek_tail,h]

private theorem going_left (s : Tape) (v : Cell) :
    s.update v .left=⟨s.leftRev.tail,peek s.leftRev 0,v::s.right⟩ := by
  cases s with | mk l c r=>cases l <;> rfl

private theorem going_right (s : Tape) (v : Cell) :
    s.update v .right=⟨v::s.leftRev,peek s.right 0,s.right.tail⟩ := by
  cases s with | mk l c r=>cases r <;> rfl

theorem SameTape.update {s t : Tape} (h : SameTape s t) (v : Cell) (m : Motion) :
    SameTape (s.update v m) (t.update v m) := by
  cases m with
  | left=>rw [going_left,going_left];exact ⟨tail_same h.left,h.left 0,cons_same h.right v⟩
  | right=>rw [going_right,going_right];exact ⟨cons_same h.left v,h.right 0,tail_same h.right⟩
  | stay=>exact ⟨h.left,rfl,h.right⟩

structure SameConfig {s : ℕ} (a b : Config s) : Prop where
  state : a.state=b.state
  input : SameTape a.x b.x
  seed : SameTape a.r b.r
  work : SameTape a.w b.w
  output : a.outRev=b.outRev

theorem SameConfig.matches {s} {a b : Config s} (h : SameConfig a b) :
    a.matches=b.matches := by
  funext r
  simp only [Config.matches,h.state,h.input.head,h.seed.head,h.work.head]

theorem SameConfig.next {s} {a b : Config s} (h : SameConfig a b) (r : Rule s) :
    SameConfig (a.next r) (b.next r) := by
  refine ⟨rfl,h.input.update ..,h.seed.update ..,h.work.update ..,?_⟩
  simp only [Config.next,h.output]

theorem equal_run (m : Machine) (fuel : List Unit) (a b : Config m.states) (h : SameConfig a b) :
    simulate m fuel a=simulate m fuel b := by
  induction fuel generalizing a b with
  | nil=>simp only [simulate,h.output]
  | cons u fuel ih=>
    simp only [simulate,h.matches]
    cases m.rules.find? b.matches with
    | none=>simp only [h.output]
    | some row=>simp only [ih _ _ (h.next row)]

private theorem empty_peek (n i : ℕ) : peek (List.replicate n none) i=none := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>rw [List.replicate_succ]; cases i with | zero=>rfl | succ i=>exact ih i

private theorem padded (l : List Cell) (n : ℕ) : sameCells (l++List.replicate n none) l := by
  induction l with
  | nil=>exact empty_peek n
  | cons v l ih=>exact cons_same ih v

theorem erased_is_blank (pre : Word) (n : ℕ) :
    SameTape (fromRight [none] (pre.map some++List.replicate n none)) (Tape.load pre) := by
  have left : sameCells [none] [] := by rintro (_|i) <;> rfl
  cases pre with
  | cons x xs=>exact ⟨left,rfl,padded (xs.map some) n⟩
  | nil=>
    cases n with
    | zero=>exact ⟨left,rfl,fun _=>rfl⟩
    | succ n=>
      rw [List.map_nil,List.nil_append,List.replicate_succ]
      exact ⟨left,rfl,padded [] n⟩

theorem resume (m : Machine) (x keep : Word) (extra : ℕ) (fuel : List Unit) :
    simulate m fuel
      ⟨0,Tape.load x,fromRight [none] (keep.map some++List.replicate (extra+1) none),
        fromRight [none] (List.replicate (keep.length+extra+1) none),[]⟩ =
    simulate m fuel (start m x keep) := by
  apply equal_run
  exact ⟨rfl,same_refl _,erased_is_blank keep _,erased_is_blank [] (keep.length+extra+1),rfl⟩

end MostLikelyDelaunay.CoinsObservable
