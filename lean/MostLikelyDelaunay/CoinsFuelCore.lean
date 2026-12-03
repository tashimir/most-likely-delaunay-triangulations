-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Registers

namespace MostLikelyDelaunay.CoinsFuel
open WordMachine StackTape TMTable Registers

structure Seven (α : Type) where
  x : α
  r : α
  t : α
  base : α
  acc : α
  level : α
  power : α

abbrev Bank := Seven Word
abbrev Ops := Seven Op

def array {α} (v : Seven α) (default : α) : Fin 13→α :=
  ![v.x,v.r,v.t,v.base,v.acc,v.level,default,default,default,default,default,default,v.power]

def heads (u : Bank) : Seven Cell := ⟨top u.x,top u.r,top u.t,top u.base,top u.acc,top u.level,top u.power⟩
def select (v : Fin 13→Cell) : Seven Cell := ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 12⟩

def edit (v : Ops) (u : Bank) : Bank :=
  ⟨v.x.apply u.x,v.r.apply u.r,v.t.apply u.t,v.base.apply u.base,v.acc.apply u.acc,
    v.level.apply u.level,v.power.apply u.power⟩

def op (x : Op := .keep) (r : Op := .keep) (t : Op := .keep)
    (base : Op := .keep) (acc : Op := .keep) (level : Op := .keep) (power : Op := .keep) : Ops :=
  ⟨x,r,t,base,acc,level,power⟩

def core (q : Fin 13) (h : Seven Cell) : Option (Fin 13 × Ops) :=
  match q.val with
  | 0=>some (1,op (base:=.push true) (power:=.push true))
  | 1=>some (2,op (base:=.push true))
  | 2=>match h.x with | none=>some (3,op) | some b=>some (2,op (x:=.pop) (t:=.push b) (base:=.push true))
  | 3=>match h.t with | none=>some (4,op) | some b=>some (3,op (x:=.push b) (t:=.pop))
  | 4=>match h.r with | none=>some (5,op) | some b=>some (4,op (r:=.pop) (t:=.push b) (base:=.push true))
  | 5=>match h.t with | none=>some (6,op) | some b=>some (5,op (r:=.push b) (t:=.pop))
  | 6=>match h.level with | none=>some (11,op) | some _=>some (7,op (level:=.pop))
  | 7=>match h.power with | none=>some (10,op) | some _=>some (8,op (power:=.pop))
  | 8=>match h.base with | none=>some (9,op) | some _=>some (8,op (t:=.push true) (base:=.pop) (acc:=.push true))
  | 9=>match h.t with | none=>some (7,op) | some _=>some (9,op (t:=.pop) (base:=.push true))
  | 10=>match h.acc with | none=>some (6,op) | some _=>some (10,op (acc:=.pop) (power:=.push true))
  | 11=>match h.base with | none=>none | some _=>some (11,op (base:=.pop))
  | _=>none

inductive Path : ℕ→Fin 13→Bank→Fin 13→Bank→Prop where
  | done (q b) : Path 0 q b q b
  | more {q b q' o n z v} : core q (heads b)=some (q',o) → Path n q' (edit o b) z v → Path (n+1) q b z v

theorem Path.then_run {a b q r z u v w} (one : Path a q u r v) (two : Path b r v z w) :
    Path (a+b) q u z w := by
  induction one with
  | done=>simpa using two
  | more h _ ih=>rw [Nat.succ_add];exact .more h (ih two)

abbrev label (d : ℕ) (q : Fin 13) : State (d+12) := ⟨d+q.val,by have:=q.isLt;omega⟩

def code (d : ℕ) : Code (d+12) 13 := fun q h=>
  if inside:q.val<d then some ⟨⟨q.val+1,by omega⟩,array (op (level:=.push true)) .keep,none⟩
  else (core ⟨q.val-d,by have:=q.isLt;omega⟩ (select h)).map (fun (next,o)=>⟨label d next,array o .keep,none⟩)

abbrev image {s} (q : State s) (b : Bank) (out : Word) : Frame s 13 := ⟨q,array b [],out⟩

private theorem updates {s} (a q : State s) (b : Bank) (o : Ops) (out : Word) :
    advance (image a b out) ⟨q,array o .keep,none⟩=image q (edit o b) out := by
  unfold advance image
  congr 1
  funext i
  fin_cases i <;> rfl

theorem core_action (d : ℕ) (q : Fin 13) (b : Bank) (out : Word) :
    action (code d) (image (label d q) b out)=
      (core q (heads b)).map (fun (next,o)=>⟨label d next,array o .keep,none⟩) := by
  unfold action code
  dsimp only [image]
  rw [dite_eq_right (show ¬(label d q).val<d by change ¬d+q.val<d;omega)]
  have eql : (⟨(label d q).val-d,by have:=q.isLt; change d+q.val-d<13;omega⟩:Fin 13)=q := by
    apply Fin.ext; change d+q.val-d=q.val;omega
  rw [eql]
  rfl

theorem real_path (d : ℕ) (out : Word) {n q b z u} (p : Path n q b z u) :
    Steps (code d) n (image (label d q) b out) (image (label d z) u out) := by
  induction p with
  | done=>exact .done _
  | more h _ ih=>
    apply Steps.more (by rw [core_action,h]; rfl)
    rw [updates]
    exact ih

def unary (n : ℕ) := List.replicate n true
def bank (x r t : Word) (b a e p : ℕ) : Bank := ⟨x,r,t,unary b,unary a,unary e,unary p⟩

theorem initialized (d : ℕ) (x r out : Word) :
    Steps (code d) d (image 0 (bank x r [] 0 0 0 0) out)
      (image (label d 0) (bank x r [] 0 0 d 0) out) := by
  suffices aux : ∀ n j : ℕ, (e:j+n=d) → Steps (code d) n
      (image (⟨j,by omega⟩:State (d+12)) (bank x r [] 0 0 j 0) out)
      (image (label d 0) (bank x r [] 0 0 d 0) out) by exact aux d 0 (by omega)
  intro n
  induction n with
  | zero=>
    intro j h
    have eq:j=d:=by omega
    subst j
    exact .done _
  | succ n ih=>
    intro j h
    apply Steps.more (i:=⟨⟨j+1,by omega⟩,array (op (level:=.push true)) .keep,none⟩)
    · unfold action code
      dsimp only [image]
      rw [dite_eq_left (show j<d by omega)]
    · rw [updates]
      exact ih (j+1) (by omega)

theorem append_steps {s k} {g:Code s k} {a b x y z} (p:Steps g a x y) (q:Steps g b y z) :
    Steps g (a+b) x z := by
  induction p with
  | done=>simpa using q
  | more h _ ih=>rw [Nat.succ_add];exact .more h (ih q)

end MostLikelyDelaunay.CoinsFuel
