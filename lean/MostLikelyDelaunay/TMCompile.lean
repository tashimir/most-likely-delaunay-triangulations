-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.TMProgram

namespace MostLikelyDelaunay.TMCompile
open WordMachine TMTable TMCall Registers TMStep TMProgram FaceCost

def degree : P→ℕ
  | .var=>1
  | .k c=>c
  | .plus p q=>degree p+degree q+1
  | .times p q=>degree p+degree q
  | .comp p q=>(degree q+2)*degree p

theorem degree_bounds (p : P) (n : ℕ) : p.atN n≤(n+2)^degree p := by
  induction p generalizing n with
  | var=>simp [P.atN,degree]
  | k c=>exact (Nat.lt_two_pow_self (n:=c)).le.trans (Nat.pow_le_pow_left (by omega) c)
  | times p q a b=>
    change p.atN n*q.atN n≤(n+2)^(degree p+degree q)
    rw [pow_add];exact Nat.mul_le_mul (a n) (b n)
  | plus p q a b=>
    let base:=n+2
    let total:=degree p+degree q
    have one : 0<base := by dsimp [base];omega
    have x : p.atN n≤base^total := (a n).trans (Nat.pow_le_pow_right one (by dsimp [total];omega))
    have y : q.atN n≤base^total := (b n).trans (Nat.pow_le_pow_right one (by dsimp [total];omega))
    change p.atN n+q.atN n≤base^(total+1)
    rw [pow_succ]
    exact (Nat.add_le_add x y).trans ((show base^total+base^total≤base^total*2 by omega).trans
      (Nat.mul_le_mul_left _ (by dsimp [base];omega)))
  | comp p q a b=>
    have big : q.atN n+2≤(n+2)^(degree q+2) := by
      have nq:=b n
      have h : 0<(n+2)^degree q := by positivity
      have g : 3≤(n+2)^2 := (by decide : 3≤(2:ℕ)^2).trans (Nat.pow_le_pow_left (by omega) 2)
      calc
        _ ≤ (n+2)^degree q*3 := by omega
        _ ≤ (n+2)^degree q*(n+2)^2 := Nat.mul_le_mul_left _ g
        _ = _ := (pow_add _ _ _).symm
    change p.atN (q.atN n)≤(n+2)^((degree q+2)*degree p)
    rw [pow_mul]
    exact (a (q.atN n)).trans (Nat.pow_le_pow_left big _)

def budget (s k : ℕ) (prepare run : P) : P :=
  .plus prepare (.plus (.times (.k (work s k (1+2*k)+2)) (powP (.plus (.plus prepare run) (.k 1)) 2)) (.k 1))

def machine {s k} (g : Code s k) (init : Routine) (prepare run : P) : Machine :=
  compile (seq init (program g)).control (degree (budget s k prepare run))

theorem native {s k} (g : Code s k) (init : Routine) (prepare run : P)
    (first : Word→Word→Frame s k) (out : Word→Word→Word)
    (start_ok : ∀ x r,∃ t,t+regBits (first x r)≤prepare.atN (x.length+r.length) ∧
      Contract init t ⟨x,r,[],[]⟩ (packed (first x r)))
    (run_ok : ∀ x r,∃ n z,n≤run.atN (x.length+r.length) ∧ Steps g n (first x r) z ∧
      action g z=none ∧ z.outRev.reverse=out x r) (x r : Word) :
    (execute (machine g init prepare run) x r).val=out x r := by
  let m:=x.length+r.length
  obtain ⟨t,ht,boot⟩:=start_ok x r
  obtain ⟨n,z,hn,path,halt,answer⟩:=run_ok x r
  obtain ⟨u,hu,workOk⟩:=program_ok g path halt
  have room : regBits (first x r)+n+1≤prepare.atN m+run.atN m+1 := by
    change t+_≤prepare.atN m at ht;change n≤run.atN m at hn;omega
  have elapsed : u≤(work s k (1+2*k)+2)*(prepare.atN m+run.atN m+1)^2 :=
    (hu.trans (quadratic s k n (regBits (first x r)))).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room 2))
  have fits : t+(u+1)≤(budget s k prepare run).atN m := by
    change t+_≤prepare.atN m at ht
    simp only [budget,P.atN,powP_at]
    omega
  have all:=boot.seq workOk
  let p:=machine g init prepare run
  have initial : tapeMatch (start p x r) ⟨x,r,[],[]⟩ := ⟨StackTape.load_rep _,StackTape.load_rep _,StackTape.load_rep _,rfl⟩
  obtain ⟨h,last,stop,shape⟩:=all (start p x r) rfl initial
  have L:=run_clock (seq init (program g)).control (degree (budget s k prepare run)) x r last stop
    (fits.trans (degree_bounds _ _))
  exact (L.trans (congrArg List.reverse shape.2.2.2)).trans answer

end MostLikelyDelaunay.TMCompile
