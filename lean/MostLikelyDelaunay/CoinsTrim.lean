-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.TMTable

namespace MostLikelyDelaunay.CoinsTrim
open WordMachine TMTable

private abbrev marker : Cell := some true

def program : Control 3 := fun (q,x,r,w)=>
  if q.val<2 then
    match r with
    | some b=>
      if q=0 ∧ w.isSome then
        some ⟨0,⟨x,.stay⟩,⟨some b,.right⟩,⟨marker,.right⟩,none⟩
      else some ⟨1,⟨x,.stay⟩,⟨none,.right⟩,⟨marker,.right⟩,none⟩
    | none=>some ⟨2,⟨x,.stay⟩,⟨none,.left⟩,⟨none,.left⟩,none⟩
  else if q=2 then
    match w with
    | some _=>some ⟨2,⟨x,.stay⟩,⟨r,.left⟩,⟨none,.left⟩,none⟩
    | none=>some ⟨3,⟨x,.stay⟩,⟨none,.right⟩,⟨none,.right⟩,none⟩
  else none

def fromRight (l : List Cell) : List Cell → Tape
  | []=>⟨l,none,[]⟩
  | c::cs=>⟨l,c,cs⟩

private def fromLeft (r : List Cell) : List Cell → Tape
  | []=>⟨[],none,r⟩
  | c::cs=>⟨cs,c,r⟩

def forward (q : State 3) (x : Tape) (out : Word) (l r wl wr : List Cell) : Config 3 :=
  ⟨q,x,fromRight l r,fromRight wl wr,out⟩

private def backward (x : Tape) (out : Word) (l r wl wr : List Cell) : Config 3 :=
  ⟨2,x,fromLeft r l,fromLeft wr wl,out⟩

private theorem stay (x : Tape) : x.update x.head .stay=x := by cases x;rfl

private theorem right_step (l : List Cell) (r : List Cell) (b v : Cell) :
    (fromRight l (b::r)).update v .right=fromRight (v::l) r := by cases r <;> rfl

private theorem keep1 (x : Tape) (out : Word) (l r wl wr : List Cell) (b : Bool) :
    step program (forward 0 x out l (some b::r) wl (marker::wr))=
      some (forward 0 x out (some b::l) r (marker::wl) wr) := by
  change some (⟨0,x.update x.head .stay,_,_,out⟩ : Config 3)=_
  rw [stay]
  cases r <;> cases wr <;> rfl

private theorem erase1 (q : State 3) (hq:q.val<2) (x : Tape) (out : Word) (l r wl : List Cell) (b : Bool) :
    step program (forward q x out l (some b::r) wl [])=
      some (forward 1 x out (none::l) r (marker::wl) []) := by
  simp only [step,program,key,forward,fromRight,hq,ite_true,Option.isSome_none,Bool.false_eq_true,and_false,
    ite_false,Option.map_some,pack,Config.next]
  rw [stay]
  cases r <;> rfl

private theorem turn (q : State 3) (hq:q.val<2) (x : Tape) (out : Word) (l wl : List Cell) :
    step program (forward q x out l [] wl [])=
      some (backward x out l [none] wl [none]) := by
  simp only [step,program,key,forward,fromRight,hq,ite_true,Option.map_some,pack,Config.next]
  rw [stay]
  cases l <;> cases wl <;> rfl

private theorem back1 (x : Tape) (out : Word) (l r wl wr : List Cell) (v : Cell) :
    step program (backward x out (v::l) r (marker::wl) wr)=
      some (backward x out l (v::r) wl (none::wr)) := by
  change some (⟨2,x.update x.head .stay,_,_,out⟩ : Config 3)=_
  rw [stay]
  cases l <;> cases wl <;> rfl

private theorem finish (x : Tape) (out : Word) (r wr : List Cell) :
    step program (backward x out [] r [] wr)=
      some (forward 3 x out [none] r [none] wr) := by
  change some (⟨3,x.update x.head .stay,_,_,out⟩ : Config 3)=_
  rw [stay]
  cases r <;> cases wr <;> rfl

private theorem rep_cons (n : ℕ) (v : Cell) (xs : List Cell) :
    List.replicate n v++v::xs=v::(List.replicate n v++xs) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [List.replicate_succ,List.cons_append,ih]

private theorem preserve (x : Tape) (out : Word) (keep extra : Word) (l wl : List Cell) :
    Runs program keep.length
      (forward 0 x out l ((keep++extra).map some) wl (List.replicate keep.length marker))
      (forward 0 x out ((keep.map some).reverse++l) (extra.map some)
        (List.replicate keep.length marker++wl) []) := by
  induction keep generalizing l wl with
  | nil=>exact .done _
  | cons b keep ih=>
    have tail:=(ih (some b::l) (marker::wl))
    have head:=keep1 x out l ((keep++extra).map some) wl (List.replicate keep.length marker) b
    simpa [List.replicate_succ,List.append_assoc,rep_cons] using Runs.more head tail

private theorem erase (q : State 3) (hq:q.val<2) (x : Tape) (out : Word) (extra : Word) (l wl : List Cell) :
    ∃ q' : State 3,q'.val<2 ∧ Runs program extra.length
      (forward q x out l (extra.map some) wl [])
      (forward q' x out (List.replicate extra.length none++l) [] (List.replicate extra.length marker++wl) []) := by
  induction extra generalizing q l wl with
  | nil=>exact ⟨q,hq,.done _⟩
  | cons b extra ih=>
    obtain ⟨q',hq',tail⟩:=ih 1 (by decide) (none::l) (marker::wl)
    have head:=erase1 q hq x out l (extra.map some) wl b
    refine ⟨q',hq',?_⟩
    simpa [List.replicate_succ',List.append_assoc] using Runs.more head tail

private theorem rewind (x : Tape) (out : Word) (l r wr : List Cell) :
    Runs program l.length
      (backward x out l r (List.replicate l.length marker) wr)
      (backward x out [] (l.reverse++r) [] (List.replicate l.length none++wr)) := by
  induction l generalizing r wr with
  | nil=>exact .done _
  | cons v l ih=>
    have head:=back1 x out l r (List.replicate l.length marker) wr v
    have tail:=ih (v::r) (none::wr)
    simpa [List.replicate_succ,List.append_assoc,rep_cons] using Runs.more head tail

theorem cut (x : Tape) (out : Word) (keep extra : Word) :
    Runs program (2*(keep.length+extra.length)+2)
      (forward 0 x out [] ((keep++extra).map some) [] (List.replicate keep.length marker))
      (forward 3 x out [none] (keep.map some++List.replicate (extra.length+1) none)
          [none] (List.replicate (keep.length+extra.length+1) none)) := by
  have a:=preserve x out keep extra [] []
  obtain ⟨q,hq,b⟩:=erase 0 (by decide) x out extra ((keep.map some).reverse++[]) (List.replicate keep.length marker++[])
  let l:=List.replicate extra.length (none:Cell)++((keep.map some).reverse++[])
  have llen : l.length=extra.length+keep.length:=by simp [l]
  have w : List.replicate extra.length marker++(List.replicate keep.length marker++[])=
      List.replicate l.length marker := by rw [List.append_nil,llen,List.replicate_append_replicate]
  rw [w] at b
  have c:=turn q hq x out l (List.replicate l.length marker)
  have d:=(rewind x out l [none] [none]).append
    (Runs.more (finish x out (l.reverse++[none]) (List.replicate l.length none++[none])) (.done _))
  have whole:=(a.append b).append (.more c d)
  have book : keep.length+extra.length+(l.length+(0+1)+1)=2*(keep.length+extra.length)+2 := by omega
  rw [book] at whole
  have R : l.reverse++[none]=keep.map some++List.replicate (extra.length+1) none := by
    simp [l,List.append_assoc,List.replicate_succ']
  have W : List.replicate l.length (none:Cell)++[none]=List.replicate (keep.length+extra.length+1) none := by
    rw [llen,Nat.add_comm extra.length keep.length,List.replicate_succ']
  rw [R,W] at whole
  exact whole

end MostLikelyDelaunay.CoinsTrim
