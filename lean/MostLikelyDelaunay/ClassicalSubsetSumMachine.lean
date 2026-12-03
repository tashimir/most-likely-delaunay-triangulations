-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.Driver
import MostLikelyDelaunay.RegisterLink

namespace MostLikelyDelaunay.ClassicalSubsetSumMachine
open WordMachine TMTable StackTape Registers RegisterLink

inductive Phase where
  | load0 (seen : Bool)
  | load1 (seen : Bool)
  | rev
  | start
  | zero
  | done
  | prop (borrow : Bool)
  | sub0 (sel borrow seen : Bool)
  | sub1 (sel borrow seen : Bool)

namespace Phase

def toNat : Phase → ℕ
  | load0 s => s.toNat
  | load1 s => 2+s.toNat
  | rev => 4
  | start => 5
  | zero => 6
  | done => 7
  | prop b => 8+b.toNat
  | sub0 a b c => 10+4*a.toNat+2*b.toNat+c.toNat
  | sub1 a b c => 18+4*a.toNat+2*b.toNat+c.toNat

def ofNat (n : ℕ) : Phase :=
  if n<2 then load0 (n==1) else
  if n<4 then load1 (n==3) else
  if n=4 then rev else
  if n=5 then start else
  if n=6 then zero else
  if n=7 then done else
  if n<10 then prop (n==9) else
  if n<18 then sub0 (decide (14≤n)) (decide (2≤(n-10)%4)) (n%2==1) else
  sub1 (decide (22≤n)) (decide (2≤(n-18)%4)) (n%2==1)

theorem toNat_lt : ∀ p : Phase, p.toNat<26
  | load0 s => by cases s <;> decide
  | load1 s => by cases s <;> decide
  | rev | start | zero | done => by decide
  | prop b => by cases b <;> decide
  | sub0 a b c => by cases a <;> cases b <;> cases c <;> decide
  | sub1 a b c => by cases a <;> cases b <;> cases c <;> decide

theorem ofNat_toNat : ∀ p : Phase, ofNat p.toNat=p
  | load0 s => by cases s <;> rfl
  | load1 s => by cases s <;> rfl
  | rev | start | zero | done => rfl
  | prop b => by cases b <;> rfl
  | sub0 a b c => by cases a <;> cases b <;> cases c <;> rfl
  | sub1 a b c => by cases a <;> cases b <;> cases c <;> rfl

end Phase

def st (p : Phase) : State 25 := ⟨p.toNat,p.toNat_lt⟩

structure Move where
  next : Phase
  x : Op
  r : Op
  a : Op
  t : Op
  emit : Cell

def borrow (c e β : Bool) : Bool := decide (c.toNat<e.toNat+β.toNat)

def Phase.move : Phase → Cell → Cell → Cell → Cell → Option Move
  | .load0 seen, some true, _, _, _ => some ⟨.load1 seen,.pop,.keep,.keep,.keep,none⟩
  | .load0 seen, some false, _, _, _ =>
    if seen then some ⟨.rev,.pop,.keep,.keep,.keep,none⟩ else none
  | .load1 seen, some d, _, _, _ => some ⟨.load0 (seen||d),.pop,.keep,.keep,.push d,none⟩
  | .rev, _, _, _, some b => some ⟨.rev,.keep,.keep,.push b,.pop,none⟩
  | .rev, _, _, _, none => some ⟨.start,.keep,.keep,.keep,.keep,none⟩
  | .start, none, _, _, _ => some ⟨.zero,.keep,.keep,.keep,.keep,none⟩
  | .start, some _, cr, _, _ => some ⟨.sub0 (cr.getD false) false false,.keep,.pop,.keep,.keep,none⟩
  | .sub0 sel β seen, some true, _, _, _ => some ⟨.sub1 sel β seen,.pop,.keep,.keep,.keep,none⟩
  | .sub0 _ β seen, some false, _, _, _ =>
    if seen then some ⟨.prop β,.pop,.keep,.keep,.keep,none⟩ else none
  | .sub1 sel β seen, some d, _, ca, _ =>
    some ⟨.sub0 sel (borrow (ca.getD false) (d&&sel) β) (seen||d),.pop,.keep,.pop,
      .push (ca.getD false ^^ (d&&sel) ^^ β),none⟩
  | .prop β, _, _, some c, _ => some ⟨.prop (!c&&β),.keep,.keep,.pop,.push (c ^^ β),none⟩
  | .prop β, _, _, none, _ => if β then none else some ⟨.rev,.keep,.keep,.keep,.keep,none⟩
  | .zero, _, _, some false, _ => some ⟨.zero,.keep,.keep,.pop,.keep,none⟩
  | .zero, _, _, none, _ => some ⟨.done,.keep,.keep,.keep,.keep,some true⟩
  | _, _, _, _, _ => none

def Move.inst (m : Move) : Instruction 25 4 := ⟨st m.next,![m.x,m.r,m.a,m.t],m.emit⟩

def code : Code 25 4 := fun q h=>((Phase.ofNat q.val).move (h 0) (h 1) (h 2) (h 3)).map Move.inst

def fr (p : Phase) (x r a t o : Word) : Frame 25 4 := ⟨st p,![x,r,a,t],o⟩

def emitTo (e : Cell) (o : Word) : Word := match e with
  | none => o
  | some b => b::o

theorem step {p : Phase} {x r a t o : Word} {m : Move} {f : Frame 25 4}
    (h : p.move (top x) (top r) (top a) (top t)=some m)
    (e : fr m.next (m.x.apply x) (m.r.apply r) (m.a.apply a) (m.t.apply t) (emitTo m.emit o)=f) :
    Steps code 1 (fr p x r a t o) f := by
  subst e
  refine .more (i:=m.inst) ?_ ?_
  · change ((Phase.ofNat p.toNat).move (top x) (top r) (top a) (top t)).map Move.inst=some m.inst
    rw [Phase.ofNat_toNat,h];rfl
  · have e : advance (fr p x r a t o) m.inst=
        fr m.next (m.x.apply x) (m.r.apply r) (m.a.apply a) (m.t.apply t) (emitTo m.emit o) := by
      simp only [advance,fr,Move.inst,Frame.mk.injEq,true_and]
      constructor
      · funext j;fin_cases j <;> rfl
      · rfl
    rw [e];exact .done _

theorem halt {p : Phase} {x r a t o : Word} (h : p.move (top x) (top r) (top a) (top t)=none) :
    action code (fr p x r a t o)=none := by
  change ((Phase.ofNat p.toNat).move (top x) (top r) (top a) (top t)).map Move.inst=none
  rw [Phase.ofNat_toNat,h];rfl

theorem retime {f g g' : Frame 25 4} {n m : ℕ} (s : Steps code n f g) (hn : n=m) (hg : g=g') :
    Steps code m f g' := hn ▸ hg ▸ s

def Halts (f : Frame 25 4) (o : Word) (N : ℕ) : Prop :=
  ∃ n z,n≤N ∧ Steps code n f z ∧ action code z=none ∧ z.outRev=o

theorem stop {p : Phase} {x r a t o : Word} (h : p.move (top x) (top r) (top a) (top t)=none)
    (N : ℕ) : Halts (fr p x r a t o) o N :=
  ⟨0,_,Nat.zero_le _,.done _,halt h,rfl⟩

theorem Halts.after {f g : Frame 25 4} {k N : ℕ} {o : Word} (s : Steps code k f g)
    (h : Halts g o N) : Halts f o (k+N) := by
  obtain ⟨n,z,hn,run,hz,ho⟩:=h
  exact ⟨k+n,z,by omega,append _ s run,hz,ho⟩

theorem Halts.mono {f : Frame 25 4} {o : Word} {N M : ℕ} (h : Halts f o N) (le : N≤M) :
    Halts f o M := by
  obtain ⟨n,z,hn,run,hz,ho⟩:=h
  exact ⟨n,z,hn.trans le,run,hz,ho⟩

def enc (ds : Word) : Word := ds.flatMap fun b=>[true,b]

theorem enc_cons (d : Bool) (ds tail : Word) : enc (d::ds) ++ tail=true::d::(enc ds ++ tail) := rfl

theorem load_ok (ds : Word) : ∀ (seen : Bool) (rest r a t o : Word), (seen||ds.any id)=true →
    Steps code (2*ds.length+1) (fr (.load0 seen) (enc ds ++ false::rest) r a t o)
      (fr .rev rest r a (ds.reverseAux t) o) := by
  induction ds with
  | nil =>
    intro seen rest r a t o h
    simp only [List.any_nil,Bool.or_false] at h
    subst h
    exact step rfl rfl
  | cons d ds ih =>
    intro seen rest r a t o h
    have h' : (seen||d||ds.any id)=true := by simpa [Bool.or_assoc] using h
    have s1 : Steps code 1 (fr (.load0 seen) (true::d::(enc ds ++ false::rest)) r a t o)
        (fr (.load1 seen) (d::(enc ds ++ false::rest)) r a t o) := step rfl rfl
    have s2 : Steps code 1 (fr (.load1 seen) (d::(enc ds ++ false::rest)) r a t o)
        (fr (.load0 (seen||d)) (enc ds ++ false::rest) r a (d::t) o) := step rfl rfl
    exact retime (append _ s1 (append _ s2 (ih (seen||d) rest r a (d::t) o h')))
      (by simp only [List.length_cons];omega) rfl

theorem load_zero (ds : Word) : ∀ (seen : Bool) (rest r a t o : Word), (seen||ds.any id)=false →
    Halts (fr (.load0 seen) (enc ds ++ false::rest) r a t o) o (2*ds.length+1) := by
  induction ds with
  | nil =>
    intro seen rest r a t o h
    simp only [List.any_nil,Bool.or_false] at h
    subst h
    exact stop rfl _
  | cons d ds ih =>
    intro seen rest r a t o h
    have h' : (seen||d||ds.any id)=false := by simpa [Bool.or_assoc] using h
    have s1 : Steps code 1 (fr (.load0 seen) (true::d::(enc ds ++ false::rest)) r a t o)
        (fr (.load1 seen) (d::(enc ds ++ false::rest)) r a t o) := step rfl rfl
    have s2 : Steps code 1 (fr (.load1 seen) (d::(enc ds ++ false::rest)) r a t o)
        (fr (.load0 (seen||d)) (enc ds ++ false::rest) r a (d::t) o) := step rfl rfl
    exact ((ih (seen||d) rest r a (d::t) o h').after s2 |>.after s1).mono
      (by simp only [List.length_cons];omega)

theorem load_cut (ds : Word) : ∀ (seen : Bool) (tail r a t o : Word), (tail=[] ∨ tail=[true]) →
    Halts (fr (.load0 seen) (enc ds ++ tail) r a t o) o (2*ds.length+1) := by
  induction ds with
  | nil =>
    intro seen tail r a t o h
    rcases h with rfl|rfl
    · exact stop rfl _
    · have s : Steps code 1 (fr (.load0 seen) [true] r a t o) (fr (.load1 seen) [] r a t o) := step rfl rfl
      exact (Halts.after s (stop rfl 0)).mono (by simp)
  | cons d ds ih =>
    intro seen tail r a t o h
    have s1 : Steps code 1 (fr (.load0 seen) (true::d::(enc ds ++ tail)) r a t o)
        (fr (.load1 seen) (d::(enc ds ++ tail)) r a t o) := step rfl rfl
    have s2 : Steps code 1 (fr (.load1 seen) (d::(enc ds ++ tail)) r a t o)
        (fr (.load0 (seen||d)) (enc ds ++ tail) r a (d::t) o) := step rfl rfl
    exact ((ih (seen||d) tail r a (d::t) o h).after s2 |>.after s1).mono
      (by simp only [List.length_cons];omega)

theorem rev_ok (t : Word) : ∀ (x r a o : Word),
    Steps code (t.length+1) (fr .rev x r a t o) (fr .start x r (t.reverseAux a) [] o) := by
  induction t with
  | nil => intro x r a o;exact step rfl rfl
  | cons b t ih =>
    intro x r a o
    have s : Steps code 1 (fr .rev x r a (b::t) o) (fr .rev x r (b::a) t o) := step rfl rfl
    exact retime (append _ s (ih x r (b::a) o)) (by simp only [List.length_cons];omega) rfl

theorem start_end (r a t o : Word) : Steps code 1 (fr .start [] r a t o) (fr .zero [] r a t o) :=
  step rfl rfl

theorem start_item (b : Bool) (x r a t o : Word) :
    Steps code 1 (fr .start (b::x) r a t o)
      (fr (.sub0 ((top r).getD false) false false) (b::x) r.tail a t o) := step rfl rfl

def subDigits (sel : Bool) : Bool → Word → Word → Word × Bool
  | β, _, [] => ([],β)
  | β, acc, d::ds =>
    let z:=subDigits sel (borrow ((top acc).getD false) (d&&sel) β) acc.tail ds
    (((top acc).getD false ^^ (d&&sel) ^^ β)::z.1,z.2)

def propBits : Bool → Word → Word × Bool
  | β, [] => ([],β)
  | β, c::cs => let z:=propBits (!c&&β) cs; ((c ^^ β)::z.1,z.2)

theorem sub_ok (sel : Bool) (ds : Word) : ∀ (β seen : Bool) (acc rest r t o : Word),
    (seen||ds.any id)=true →
    Steps code (2*ds.length+1) (fr (.sub0 sel β seen) (enc ds ++ false::rest) r acc t o)
      (fr (.prop (subDigits sel β acc ds).2) rest r (acc.drop ds.length)
        ((subDigits sel β acc ds).1.reverseAux t) o) := by
  induction ds with
  | nil =>
    intro β seen acc rest r t o h
    simp only [List.any_nil,Bool.or_false] at h
    subst h
    exact step rfl rfl
  | cons d ds ih =>
    intro β seen acc rest r t o h
    have h' : (seen||d||ds.any id)=true := by simpa [Bool.or_assoc] using h
    let c:=(top acc).getD false
    have s1 : Steps code 1 (fr (.sub0 sel β seen) (true::d::(enc ds ++ false::rest)) r acc t o)
        (fr (.sub1 sel β seen) (d::(enc ds ++ false::rest)) r acc t o) := step rfl rfl
    have s2 : Steps code 1 (fr (.sub1 sel β seen) (d::(enc ds ++ false::rest)) r acc t o)
        (fr (.sub0 sel (borrow c (d&&sel) β) (seen||d)) (enc ds ++ false::rest) r acc.tail
          ((c ^^ (d&&sel) ^^ β)::t) o) := step rfl rfl
    exact retime (append _ s1 (append _ s2 (ih _ _ acc.tail rest r _ o h')))
      (by simp only [List.length_cons];omega) (by rw [List.drop_tail];rfl)

theorem sub_zero (sel : Bool) (ds : Word) : ∀ (β seen : Bool) (acc rest r t o : Word),
    (seen||ds.any id)=false →
    Halts (fr (.sub0 sel β seen) (enc ds ++ false::rest) r acc t o) o (2*ds.length+1) := by
  induction ds with
  | nil =>
    intro β seen acc rest r t o h
    simp only [List.any_nil,Bool.or_false] at h
    subst h
    exact stop rfl _
  | cons d ds ih =>
    intro β seen acc rest r t o h
    have h' : (seen||d||ds.any id)=false := by simpa [Bool.or_assoc] using h
    let c:=(top acc).getD false
    have s1 : Steps code 1 (fr (.sub0 sel β seen) (true::d::(enc ds ++ false::rest)) r acc t o)
        (fr (.sub1 sel β seen) (d::(enc ds ++ false::rest)) r acc t o) := step rfl rfl
    have s2 : Steps code 1 (fr (.sub1 sel β seen) (d::(enc ds ++ false::rest)) r acc t o)
        (fr (.sub0 sel (borrow c (d&&sel) β) (seen||d)) (enc ds ++ false::rest) r acc.tail
          ((c ^^ (d&&sel) ^^ β)::t) o) := step rfl rfl
    exact ((ih _ _ acc.tail rest r _ o h').after s2 |>.after s1).mono
      (by simp only [List.length_cons];omega)

theorem sub_cut (sel : Bool) (ds : Word) : ∀ (β seen : Bool) (acc tail r t o : Word),
    (tail=[] ∨ tail=[true]) →
    Halts (fr (.sub0 sel β seen) (enc ds ++ tail) r acc t o) o (2*ds.length+1) := by
  induction ds with
  | nil =>
    intro β seen acc tail r t o h
    rcases h with rfl|rfl
    · exact stop rfl _
    · have s : Steps code 1 (fr (.sub0 sel β seen) [true] r acc t o)
          (fr (.sub1 sel β seen) [] r acc t o) := step rfl rfl
      exact (Halts.after s (stop rfl 0)).mono (by simp)
  | cons d ds ih =>
    intro β seen acc tail r t o h
    let c:=(top acc).getD false
    have s1 : Steps code 1 (fr (.sub0 sel β seen) (true::d::(enc ds ++ tail)) r acc t o)
        (fr (.sub1 sel β seen) (d::(enc ds ++ tail)) r acc t o) := step rfl rfl
    have s2 : Steps code 1 (fr (.sub1 sel β seen) (d::(enc ds ++ tail)) r acc t o)
        (fr (.sub0 sel (borrow c (d&&sel) β) (seen||d)) (enc ds ++ tail) r acc.tail
          ((c ^^ (d&&sel) ^^ β)::t) o) := step rfl rfl
    exact ((ih _ _ acc.tail tail r _ o h).after s2 |>.after s1).mono
      (by simp only [List.length_cons];omega)

theorem prop_ok (acc : Word) : ∀ (β : Bool) (x r t o : Word), (propBits β acc).2=false →
    Steps code (acc.length+1) (fr (.prop β) x r acc t o)
      (fr .rev x r [] ((propBits β acc).1.reverseAux t) o) := by
  induction acc with
  | nil =>
    intro β x r t o h
    change β=false at h
    subst h
    exact step rfl rfl
  | cons c cs ih =>
    intro β x r t o h
    have s : Steps code 1 (fr (.prop β) x r (c::cs) t o) (fr (.prop (!c&&β)) x r cs ((c ^^ β)::t) o) :=
      step rfl rfl
    exact retime (append _ s (ih (!c&&β) x r ((c ^^ β)::t) o h))
      (by simp only [List.length_cons];omega) rfl

theorem prop_under (acc : Word) : ∀ (β : Bool) (x r t o : Word), (propBits β acc).2=true →
    Halts (fr (.prop β) x r acc t o) o acc.length := by
  induction acc with
  | nil =>
    intro β x r t o h
    change β=true at h
    subst h
    exact stop rfl _
  | cons c cs ih =>
    intro β x r t o h
    have s : Steps code 1 (fr (.prop β) x r (c::cs) t o) (fr (.prop (!c&&β)) x r cs ((c ^^ β)::t) o) :=
      step rfl rfl
    exact ((ih (!c&&β) x r ((c ^^ β)::t) o h).after s).mono (by simp only [List.length_cons];omega)

theorem zero_run (acc : Word) : ∀ (x r t o : Word),
    Halts (fr .zero x r acc t o) (bif acc.all (fun b=>!b) then true::o else o) (acc.length+1) := by
  induction acc with
  | nil =>
    intro x r t o
    have s : Steps code 1 (fr .zero x r [] t o) (fr .done x r [] t (true::o)) := step rfl rfl
    exact (Halts.after s (stop rfl 0)).mono (by simp)
  | cons c cs ih =>
    intro x r t o
    cases c with
    | false =>
      have s : Steps code 1 (fr .zero x r (false::cs) t o) (fr .zero x r cs t o) := step rfl rfl
      exact ((ih x r t o).after s).mono (by simp only [List.length_cons];omega)
    | true => exact stop rfl _

end MostLikelyDelaunay.ClassicalSubsetSumMachine
