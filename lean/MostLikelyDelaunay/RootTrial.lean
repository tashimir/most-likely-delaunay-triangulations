-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.PolynomialBudget

namespace MostLikelyDelaunay.RootTrial
open WordMachine Registers TMTable CoinsFuel CoinsPoly
open StackTape RegisterLink

private def inst {s} (q : State s) (ops : Ops) (o : Cell := none) : Instruction s 13 :=
  ⟨q,array ops .keep,o⟩

private theorem updated {s} (q z : State s) (b : Bank) (v : Ops) (new : Cell) (o : Word) :
    advance (image q b o) (inst z v new) =
      image z (edit v b) (match new with | some t => t::o | none => o) := by
  unfold advance inst image
  congr 1
  · funext j
    fin_cases j <;> rfl
  · cases new <;> rfl

private theorem go {s n} {g : Code s 13} {a q : State s} {b : Bank} {o : Word}
    (v : Ops) (out : Cell) {z} (step : action g (image a b o)=some (inst q v out))
    (rest : Steps g n (image q (edit v b) (match out with | some t=>t::o | none=>o)) z) :
    Steps g (n+1) (image a b o) z := by
  apply Steps.more step
  rw [updated]
  cases out <;> exact rest

def init : Code 1 13 := fun q h =>
  if q=0 then some (if (h 1).isSome then inst 0 (op (r:=.pop)) else inst 1 op)
  else (h 0).map fun _=>inst 1 (op (x:=.pop) (r:=.push true))

private theorem clear (x r : Word) : Steps init (r.length+1)
    (image 0 (clean x r 0) []) (image 1 (clean x [] 0) []) := by
  induction r with
  | nil => exact go op none rfl (.done _)
  | cons b bs ih => exact go (op (r:=.pop)) none rfl ih

private theorem trans (x : Word) (n : ℕ) : Steps init x.length (image 1 (clean x (unary n) 0) [])
    (image 1 (clean [] (unary (n+x.length)) 0) []) := by
  induction x generalizing n with
  | nil => exact .done _
  | cons b bs ih =>
    have h:=go (g:=init) (a:=1) (b:=clean (b::bs) (unary n) 0) (o:=[])
      (op (x:=.pop) (r:=.push true)) none rfl (ih (n+1))
    simpa only [List.length_cons,show n+1+bs.length=n+(bs.length+1) by omega] using h

theorem start (x r : Word) : Steps init (r.length+1+x.length)
    (image 0 (clean x r 0) []) (image 1 (clean [] (unary x.length) 0) []) ∧
    action init (image 1 (clean [] (unary x.length) 0) [])=none := by
  exact ⟨by simpa only [Nat.zero_add] using append _ (clear x r) (trans x 0),rfl⟩

def compare : Code 3 13 := fun q h=>
  match q.val with
  | 0 => if (h 1).isNone then some (inst 3 op)
         else if (h 12).isNone then some (inst 1 op)
         else some (inst 0 (op (r:=.pop) (t:=.push true) (power:=.pop)))
  | 1 => if (h 2).isNone then some (inst 2 (op (x:=.push true)))
         else some (inst 1 (op (r:=.push true) (t:=.pop)))
  | 2 => none
  | _ => (h 0).map fun _=>inst 3 (op (x:=.pop)) (some true)

def state (q : State 3) (j n scratch pow out : ℕ) : Frame 3 13 :=
  image q (bank (unary j) (unary n) (unary scratch) 0 0 0 pow) (unary out)

private theorem scan (t j n left pow : ℕ) : Steps compare t (state 0 j (n+t) left (pow+t) 0)
    (state 0 j n (left+t) pow 0) := by
  induction t generalizing left with
  | zero=>exact .done _
  | succ t ih=>
    rw [show left+(t+1)=left+1+t by omega]
    exact go (op (r:=.pop) (t:=.push true) (power:=.pop)) none rfl (ih (left+1))

private theorem restore (j n t : ℕ) : Steps compare (t+1) (state 1 j n t 0 0)
    (state 2 (j+1) (n+t) 0 0 0) := by
  induction t generalizing n with
  | zero=>exact go (op (x:=.push true)) none rfl (.done _)
  | succ t ih=>
    rw [show n+(t+1)=n+1+t by omega]
    exact go (op (r:=.push true) (t:=.pop)) none rfl (ih (n+1))

private theorem emit (j scratch pow o : ℕ) : Steps compare j (state 3 j 0 scratch pow o)
    (state 3 0 0 scratch pow (o+j)) := by
  induction j generalizing o with
  | zero=>exact .done _
  | succ j ih=>
    rw [show o+(j+1)=o+1+j by omega]
    exact go (op (x:=.pop)) (some true) rfl (ih (o+1))

theorem retry (j n v : ℕ) (bad : v<n) : Steps compare (2*v+2)
    (state 0 j n 0 v 0) (state 2 (j+1) n 0 0 0) := by
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (show n-v≠0 by omega)
  have nEq : k+1+v=n := by omega
  have a:=scan v j (k+1) 0 0
  simp only [Nat.zero_add,nEq] at a
  have b : Steps compare 1 (state 0 j (k+1) v 0 0) (state 1 j (k+1) v 0 0) :=
    go op none rfl (.done _)
  have h:=append _ (append _ a b) (restore j (k+1) v)
  simpa only [nEq,show v+1+(v+1)=2*v+2 by omega] using h

theorem success (j n v : ℕ) (good : n≤v) : Steps compare (n+1+j)
    (state 0 j n 0 v 0) (state 3 0 0 n (v-n) j) := by
  have a:=scan n j 0 0 (v-n)
  simp only [Nat.zero_add,Nat.sub_add_cancel good] at a
  have b : Steps compare 1 (state 0 j 0 n (v-n) 0) (state 3 j 0 n (v-n) 0) :=
    go op none rfl (.done _)
  simpa only [Nat.zero_add] using append _ (append _ a b) (emit j n (v-n) 0)

end MostLikelyDelaunay.RootTrial
