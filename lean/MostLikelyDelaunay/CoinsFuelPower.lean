-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CoinsFuelCore

namespace MostLikelyDelaunay.CoinsFuel
open WordMachine StackTape

private theorem copies (x r : Word) (t b a e p : ℕ) :
    Path b 8 (bank x r (unary t) b a e p) 8 (bank x r (unary (t+b)) 0 (a+b) e p) := by
  induction b generalizing t a with
  | zero=>exact .done _ _
  | succ b ih=>
    apply Path.more (q':=8) (o:=op (t:=.push true) (base:=.pop) (acc:=.push true)) rfl
    change Path _ _ (bank x r (unary (t+1)) b (a+1) e p) _ _
    simpa only [Nat.succ_add,Nat.add_succ] using ih (t+1) (a+1)

private theorem restores (x r : Word) (t b a e p : ℕ) :
    Path t 9 (bank x r (unary t) b a e p) 9 (bank x r [] (b+t) a e p) := by
  induction t generalizing b with
  | zero=>exact .done _ _
  | succ t ih=>
    apply Path.more (q':=9) (o:=op (t:=.pop) (base:=.push true)) rfl
    change Path _ _ (bank x r (unary t) (b+1) a e p) _ _
    simpa only [Nat.succ_add,Nat.add_succ] using ih (b+1)

private theorem one (x r : Word) (b a e p : ℕ) :
    Path (2*b+3) 7 (bank x r [] b a e (p+1)) 7 (bank x r [] b (a+b) e p) := by
  have m:=copies x r 0 b a e p
  simp only [Nat.zero_add] at m
  have n:=restores x r b 0 (a+b) e p
  simp only [Nat.zero_add] at n
  have start : Path 1 7 (bank x r [] b a e (p+1)) 8 (bank x r [] b a e p) :=
    .more (q':=8) (o:=op (power:=.pop)) rfl (.done _ _)
  have mid : Path 1 8 (bank x r (unary b) 0 (a+b) e p) 9 (bank x r (unary b) 0 (a+b) e p) :=
    .more (q':=9) (o:=op) rfl (.done _ _)
  have endLoop : Path 1 9 (bank x r [] b (a+b) e p) 7 (bank x r [] b (a+b) e p) :=
    .more (q':=7) (o:=op) rfl (.done _ _)
  exact (show 1+b+1+b+1=2*b+3 by omega) ▸ ((((start.then_run m).then_run mid).then_run n).then_run endLoop)

private theorem product (x r : Word) (b a e p : ℕ) :
    Path (p*(2*b+3)) 7 (bank x r [] b a e p) 7 (bank x r [] b (a+p*b) e 0) := by
  induction p generalizing a with
  | zero=>simpa using Path.done 7 (bank x r [] b a e 0)
  | succ p ih=>
    have z:=(one x r b a e p).then_run (ih (a+b))
    simpa only [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using z

private theorem transfer (x r : Word) (b a e p : ℕ) :
    Path a 10 (bank x r [] b a e p) 10 (bank x r [] b 0 e (p+a)) := by
  induction a generalizing p with
  | zero=>exact .done _ _
  | succ a ih=>
    apply Path.more (q':=10) (o:=op (acc:=.pop) (power:=.push true)) rfl
    change Path _ _ (bank x r [] b a e (p+1)) _ _
    simpa only [Nat.succ_add,Nat.add_succ] using ih (p+1)

def multTime (b p : ℕ) := p*(2*b+3)+p*b+3

theorem multiply (x r : Word) (b p e : ℕ) :
    Path (multTime b p) 6 (bank x r [] b 0 (e+1) p) 6 (bank x r [] b 0 e (p*b)) := by
  have st : Path 1 6 (bank x r [] b 0 (e+1) p) 7 (bank x r [] b 0 e p) :=
    .more (q':=7) (o:=op (level:=.pop)) rfl (.done _ _)
  have a:=product x r b 0 e p
  have bdy : Path 1 7 (bank x r [] b (p*b) e 0) 10 (bank x r [] b (p*b) e 0) :=
    .more (q':=10) (o:=op) rfl (.done _ _)
  have c:=transfer x r b (p*b) e 0
  have endLoop : Path 1 10 (bank x r [] b 0 e (p*b)) 6 (bank x r [] b 0 e (p*b)) :=
    .more (q':=6) (o:=op) rfl (.done _ _)
  simp only [Nat.zero_add] at a c
  have z:=((((st.then_run a).then_run bdy).then_run c).then_run endLoop)
  rw [show 1+p*(2*b+3)+1+p*b+1=multTime b p by unfold multTime;omega] at z
  exact z

private theorem clean (x r : Word) (b p : ℕ) :
    Path b 11 (bank x r [] b 0 0 p) 11 (bank x r [] 0 0 0 p) := by
  induction b with
  | zero=>exact .done _ _
  | succ n ih=>exact .more (q':=11) (o:=op (base:=.pop)) rfl ih

def powerTime (b p : ℕ) : ℕ→ℕ
  | 0=>1+b
  | e+1=>multTime b p+powerTime b (p*b) e

theorem power (x r : Word) (b p e : ℕ) :
    Path (powerTime b p e) 6 (bank x r [] b 0 e p) 11 (bank x r [] 0 0 0 (p*b^e)) := by
  induction e generalizing p with
  | zero=>
    have st : Path 1 6 (bank x r [] b 0 0 p) 11 (bank x r [] b 0 0 p) :=
      .more (q':=11) (o:=op) rfl (.done _ _)
    simpa [powerTime] using st.then_run (clean x r b p)
  | succ e ih=>
    have z:=(multiply x r b p e).then_run (ih (p*b))
    simpa only [powerTime,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using z

end MostLikelyDelaunay.CoinsFuel
