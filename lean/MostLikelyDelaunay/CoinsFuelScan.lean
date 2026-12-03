-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CoinsFuelCore

namespace MostLikelyDelaunay.CoinsFuel
open WordMachine StackTape

private theorem scanX (x r t : Word) (b e : ℕ) :
    Path x.length 2 (bank x r t b 0 e 1) 2 (bank [] r (x.reverse++t) (b+x.length) 0 e 1) := by
  induction x generalizing t b with
  | nil=>simpa using Path.done 2 (bank [] r t b 0 e 1)
  | cons c x ih=>
    apply Path.more (q':=2) (o:=op (x:=.pop) (t:=.push c) (base:=.push true)) rfl
    change Path _ _ (bank x r (c::t) (b+1) 0 e 1) _ _
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (c::t) (b+1)

private theorem restoreX (x r t : Word) (b e : ℕ) :
    Path t.length 3 (bank x r t b 0 e 1) 3 (bank (t.reverse++x) r [] b 0 e 1) := by
  induction t generalizing x with
  | nil=>simpa using Path.done 3 (bank x r [] b 0 e 1)
  | cons c t ih=>
    apply Path.more (q':=3) (o:=op (x:=.push c) (t:=.pop)) rfl
    change Path _ _ (bank (c::x) r t b 0 e 1) _ _
    simpa [List.append_assoc] using ih (c::x)

private theorem scanR (x r t : Word) (b e : ℕ) :
    Path r.length 4 (bank x r t b 0 e 1) 4 (bank x [] (r.reverse++t) (b+r.length) 0 e 1) := by
  induction r generalizing t b with
  | nil=>simpa using Path.done 4 (bank x [] t b 0 e 1)
  | cons c r ih=>
    apply Path.more (q':=4) (o:=op (r:=.pop) (t:=.push c) (base:=.push true)) rfl
    change Path _ _ (bank x r (c::t) (b+1) 0 e 1) _ _
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (c::t) (b+1)

private theorem restoreR (x r t : Word) (b e : ℕ) :
    Path t.length 5 (bank x r t b 0 e 1) 5 (bank x (t.reverse++r) [] b 0 e 1) := by
  induction t generalizing r with
  | nil=>simpa using Path.done 5 (bank x r [] b 0 e 1)
  | cons c t ih=>
    apply Path.more (q':=5) (o:=op (r:=.push c) (t:=.pop)) rfl
    change Path _ _ (bank x (c::r) t b 0 e 1) _ _
    simpa [List.append_assoc] using ih (c::r)

private theorem toX (r t : Word) (b e : ℕ) :
    Path 1 2 (bank [] r t b 0 e 1) 3 (bank [] r t b 0 e 1) :=
  Path.more (q':=3) (o:=op) rfl (.done _ _)
private theorem toR (x r : Word) (b e : ℕ) :
    Path 1 3 (bank x r [] b 0 e 1) 4 (bank x r [] b 0 e 1) :=
  Path.more (q':=4) (o:=op) rfl (.done _ _)
private theorem fromR (x t : Word) (b e : ℕ) :
    Path 1 4 (bank x [] t b 0 e 1) 5 (bank x [] t b 0 e 1) :=
  Path.more (q':=5) (o:=op) rfl (.done _ _)
private theorem ready (x r : Word) (b e : ℕ) :
    Path 1 5 (bank x r [] b 0 e 1) 6 (bank x r [] b 0 e 1) :=
  Path.more (q':=6) (o:=op) rfl (.done _ _)

theorem measure (x r : Word) (d : ℕ) :
    Path (2*(x.length+r.length)+6) 0 (bank x r [] 0 0 d 0) 6
      (bank x r [] (x.length+r.length+2) 0 d 1) := by
  have start : Path 2 0 (bank x r [] 0 0 d 0) 2 (bank x r [] 2 0 d 1) :=
    Path.more (q':=1) (o:=op (base:=.push true) (power:=.push true)) rfl
      (Path.more (q':=2) (o:=op (base:=.push true)) rfl (.done _ _))
  have a:=scanX x r [] 2 d
  simp only [List.append_nil] at a
  have b:=restoreX [] r x.reverse (2+x.length) d
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at b
  have c:=scanR x r [] (2+x.length) d
  simp only [List.append_nil] at c
  have e:=restoreR x [] r.reverse (2+x.length+r.length) d
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at e
  have first:=(((start.then_run a).then_run (toX ..)).then_run b).then_run (toR ..)
  have all:=(((first.then_run c).then_run (fromR ..)).then_run e).then_run (ready ..)
  rw [show 2+x.length+1+x.length+1+r.length+1+r.length+1=2*(x.length+r.length)+6 by omega,
    show 2+x.length+r.length=x.length+r.length+2 by omega] at all
  exact all

end MostLikelyDelaunay.CoinsFuel
