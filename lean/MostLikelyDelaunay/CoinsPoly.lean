-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.CoinsFuelNative
import MostLikelyDelaunay.RegisterLink

namespace MostLikelyDelaunay.CoinsPoly
open WordMachine StackTape TMTable Registers CoinsFuel FaceCost

def eval (n : ℕ) : List ℕ→ℕ
  | []=>0
  | c::cs=>eval n cs*n+c

private def plus : List ℕ→List ℕ→List ℕ
  | [],bs=>bs
  | as,[]=>as
  | a::as,b::bs=>(a+b)::plus as bs

private theorem plus_ok (n : ℕ) (a b : List ℕ) : eval n (plus a b)=eval n a+eval n b := by
  induction a generalizing b with
  | nil=>simp [plus,eval]
  | cons c cs ih=>cases b with
    | nil=>simp [plus,eval]
    | cons d ds=>simp only [plus,eval,ih];ring

private def times : List ℕ→List ℕ→List ℕ
  | [],_=>[]
  | a::as,bs=>plus (bs.map (a*·)) (0::times as bs)

private theorem scale_ok (n a : ℕ) (bs : List ℕ) : eval n (bs.map (a*·))=a*eval n bs := by
  induction bs with
  | nil=>simp [eval]
  | cons c cs ih=>simp only [List.map_cons,eval,ih];ring

private theorem times_ok (n : ℕ) (a b : List ℕ) : eval n (times a b)=eval n a*eval n b := by
  induction a with
  | nil=>simp [times,eval]
  | cons c cs ih=>simp only [times,plus_ok,scale_ok,eval,ih];ring

private def substP : List ℕ→List ℕ→List ℕ
  | [],_=>[]
  | c::cs,bs=>plus [c] (times (substP cs bs) bs)

private theorem subst_ok (n : ℕ) (a b : List ℕ) : eval n (substP a b)=eval (eval n b) a := by
  induction a with
  | nil=>rfl
  | cons c cs ih=>simp [substP,plus_ok,times_ok,eval,ih,Nat.add_comm]

def coeff : P→List ℕ
  | .var=>[0,1]
  | .k c=>[c]
  | .plus a b=>plus (coeff a) (coeff b)
  | .times a b=>times (coeff a) (coeff b)
  | .comp a b=>substP (coeff a) (coeff b)

theorem coeff_ok (p : P) (n : ℕ) : eval n (coeff p)=p.atN n := by
  induction p generalizing n with
  | var=>simp [coeff,eval,P.atN]
  | k c=>simp [coeff,eval,P.atN]
  | plus a b ha hb=>rw [coeff,plus_ok,ha,hb];rfl
  | times a b ha hb=>rw [coeff,times_ok,ha,hb];rfl
  | comp a b ha hb=>rw [coeff,subst_ok,ha,hb];rfl

abbrev clean (x r : Word) (p : ℕ) := bank x r [] 0 0 0 p

structure Block (f : ℕ→ℕ→ℕ) where
  s : ℕ
  program : Code s 13
  cap : P
  correct : ∀ (x r out : Word) (p : ℕ),∃ (t : ℕ) (z : State s),
    t+x.length+f x.length p≤cap.atN (x.length+p) ∧
    Steps program t (image 0 (clean x r p) out) (image z (clean x r (f x.length p)) out) ∧
    action program (image z (clean x r (f x.length p)) out)=none

def join {f g} (a : Block f) (b : Block g) : Block (fun n p=>g n (f n p)) where
  s:=TMLink.states a.s b.s
  program:=RegisterLink.link a.program b.program (fun _=>0)
  cap:=.plus a.cap (.plus (.comp b.cap a.cap) (.k 1))
  correct:=by
    intro x r out p
    obtain ⟨i,q,ti,one,stop⟩:=a.correct x r out p
    obtain ⟨j,u,tj,two,halt⟩:=b.correct x r out (f x.length p)
    refine ⟨i+j+1,TMLink.right a.s b.s u,?_,RegisterLink.sequence a.program b.program (fun _=>0) one stop two,
      RegisterLink.finish a.program b.program (fun _=>0) _ halt⟩
    have h:=b.cap.monotone (show x.length+f x.length p≤a.cap.atN (x.length+p) by omega)
    simp only [P.atN]
    omega

private theorem updated {s} (a q : State s) (b : Bank) (o : Ops) (out : Word) :
    advance (image a b out) ⟨q,array o .keep,none⟩=image q (edit o b) out := by
  unfold advance image
  congr 1
  funext i
  fin_cases i <;> rfl

def addCode (c : ℕ) : Code c 13 := fun q _=>
  if h:q.val<c then some ⟨⟨q.val+1,by omega⟩,array (op (power:=.push true)) .keep,none⟩ else none

private theorem add_path (c : ℕ) (x r out : Word) (n j p : ℕ) (h : j+n=c) :
    Steps (addCode c) n (image (⟨j,by omega⟩:State c) (clean x r p) out)
      (image ⟨c,by omega⟩ (clean x r (p+n)) out) := by
  induction n generalizing j p with
  | zero=>have eq:j=c:=by omega
          subst j
          exact .done _
  | succ n ih=>
    apply Steps.more (i:=⟨⟨j+1,by omega⟩,array (op (power:=.push true)) .keep,none⟩)
    · unfold action addCode
      rw [dite_eq_left (show j<c by omega)]
    · rw [updated]
      change Steps _ n (image ⟨j+1,_⟩ (clean x r (p+1)) out) _
      simpa only [Nat.succ_add,Nat.add_succ] using ih (j+1) (p+1) (by omega)

def add (c : ℕ) : Block (fun _ p=>p+c) where
  s:=c
  program:=addCode c
  cap:=.plus .var (.k (2*c))
  correct:=by
    intro x r out p
    refine ⟨c,⟨c,by omega⟩,?_,add_path c x r out c 0 p (by omega),?_⟩
    · simp only [P.atN];omega
    · unfold action addCode
      simp

def countCode : Code 2 13 := fun q h=>
  if q=0 then
    match h 0 with
    | none=>some ⟨1,array (op (level:=.push true)) .keep,none⟩
    | some b=>some ⟨0,array (op (x:=.pop) (t:=.push b) (base:=.push true)) .keep,none⟩
  else if q=1 then
    match h 2 with
    | none=>some ⟨2,array op .keep,none⟩
    | some b=>some ⟨1,array (op (x:=.push b) (t:=.pop)) .keep,none⟩
  else none

private theorem count_forward (x r t out : Word) (b p : ℕ) :
    Steps countCode x.length (image 0 (bank x r t b 0 0 p) out)
      (image 0 (bank [] r (x.reverse++t) (b+x.length) 0 0 p) out) := by
  induction x generalizing b t with
  | nil=>simpa using Steps.done (g:=countCode) (image 0 (bank [] r t b 0 0 p) out)
  | cons a xs ih=>
    apply Steps.more (i:=⟨0,array (op (x:=.pop) (t:=.push a) (base:=.push true)) .keep,none⟩) rfl
    rw [updated]
    change Steps _ xs.length (image 0 (bank xs r (a::t) (b+1) 0 0 p) out) _
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (a::t) (b+1)

private theorem count_back (x r t out : Word) (b p : ℕ) :
    Steps countCode t.length (image 1 (bank x r t b 0 1 p) out)
      (image 1 (bank (t.reverse++x) r [] b 0 1 p) out) := by
  induction t generalizing x with
  | nil=>simpa using Steps.done (g:=countCode) (image 1 (bank x r [] b 0 1 p) out)
  | cons a ts ih=>
    apply Steps.more (i:=⟨1,array (op (x:=.push a) (t:=.pop)) .keep,none⟩) rfl
    rw [updated]
    change Steps _ ts.length (image 1 (bank (a::x) r ts b 0 1 p) out) _
    simpa [List.append_assoc] using ih (a::x)

private theorem count_ok (x r out : Word) (p : ℕ) :
    Steps countCode (2*x.length+2) (image 0 (clean x r p) out) (image 2 (bank x r [] x.length 0 1 p) out) := by
  have a:=count_forward x r [] out 0 p
  have b:=count_back [] r x.reverse out x.length p
  simp only [List.append_nil,Nat.zero_add] at a
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at b
  have i : Steps countCode 1 (image 0 (bank [] r x.reverse x.length 0 0 p) out)
      (image 1 (bank [] r x.reverse x.length 0 1 p) out) :=
    .more (i:=⟨1,array (op (level:=.push true)) .keep,none⟩) rfl (by rw [updated];exact .done _)
  have j : Steps countCode 1 (image 1 (bank x r [] x.length 0 1 p) out)
      (image 2 (bank x r [] x.length 0 1 p) out) :=
    .more (i:=⟨2,array op .keep,none⟩) rfl (by rw [updated];exact .done _)
  convert append_steps (append_steps (append_steps a i) b) j using 1;omega

def multiply : Block (fun n p=>p*n) where
  s:=TMLink.states 2 (0+12)
  program:=RegisterLink.link countCode (CoinsFuel.code 0) (fun _=>label 0 6)
  cap:=.times (.k 16) (.times (.plus .var (.k 2)) (.plus .var (.k 2)))
  correct:=by
    intro x r out p
    let b:=x.length
    have one:=count_ok x r out p
    have two:=real_path 0 out (power x r b p 1)
    simp only [pow_one] at two
    have done : action (CoinsFuel.code 0) (image (label 0 11) (clean x r (p*b)) out)=none := by
      rw [core_action];rfl
    refine ⟨2*b+2+powerTime b p 1+1,_,?_,RegisterLink.sequence _ _ _ one (by rfl) two,
      RegisterLink.finish _ _ _ _ done⟩
    simp only [P.atN,powerTime,multTime]
    change 2*b+2+(p*(2*b+3)+p*b+3+(1+b))+1+b+p*b≤16*((b+p+2)*(b+p+2))
    nlinarith only [Nat.zero_le b,Nat.zero_le p,Nat.zero_le (p*b),Nat.zero_le (b*b),Nat.zero_le (p*p)]

def horner (n p : ℕ) : List ℕ→ℕ
  | []=>p
  | c::cs=>horner n p cs*n+c

theorem horner_zero (n : ℕ) (cs : List ℕ) : horner n 0 cs=eval n cs := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>change horner n 0 cs*n+c=_;rw [ih];rfl

def terms : (cs : List ℕ)→Block (fun n p=>horner n p cs)
  | []=>add 0
  | c::cs=>join (join (terms cs) multiply) (add c)

abbrev evaluator (p : P) := terms (coeff p)

theorem evaluate (p : P) (x r out : Word) :
    ∃ (t : ℕ) (q : State (evaluator p).s),
      t+x.length+p.atN x.length≤(evaluator p).cap.atN x.length ∧
      Steps (evaluator p).program t (image 0 (clean x r 0) out) (image q (clean x r (p.atN x.length)) out) ∧
      action (evaluator p).program (image q (clean x r (p.atN x.length)) out)=none := by
  simpa only [horner_zero,coeff_ok,Nat.add_zero] using (evaluator p).correct x r out 0

end MostLikelyDelaunay.CoinsPoly
