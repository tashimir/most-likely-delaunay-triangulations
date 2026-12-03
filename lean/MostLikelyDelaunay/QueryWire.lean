-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.CompletionBudget
import MostLikelyDelaunay.BitArithmeticWords

namespace MostLikelyDelaunay.QueryWire
open CompletionBudget BitArithmeticWords GridCurves

def numeral (v : ℕ) : Meter (List Bool) :=
  let d:=v.log2+1
  ⟨CompletionBudget.numeral v,(d+1)*(4*(d+1)^2+4)⟩

def rational (x : ℚ) : Meter (List Bool) :=
  let a:=numeral x.num.natAbs
  let b:=numeral x.den
  ⟨decide (x.num<0)::(a.val++b.val),a.cost+b.cost+2*qbits x+2⟩

theorem rational_val (x : ℚ) : (rational x).val=CompletionBudget.rational x := rfl

private theorem numeral_bound (v : ℕ) : (numeral v).cost≤8*(v.log2+2)^3 := by
  change (v.log2+1+1)*(4*(v.log2+1+1)^2+4)≤_
  nlinarith only [Nat.zero_le (v.log2^3),Nat.zero_le (v.log2^2),Nat.zero_le v.log2]

theorem rational_bound (x : ℚ) : (rational x).cost≤16*(qbits x)^3 := by
  have a:=numeral_bound x.num.natAbs
  have b:=numeral_bound x.den
  change _+_+2*qbits x+2≤_
  unfold qbits
  nlinarith only [a,b,Nat.zero_le (x.num.natAbs.log2^3),Nat.zero_le (x.den.log2^3),
    Nat.zero_le (x.num.natAbs.log2^2),Nat.zero_le (x.den.log2^2),
    Nat.zero_le (x.num.natAbs.log2*x.den.log2),Nat.zero_le (x.num.natAbs.log2^2*x.den.log2),
    Nat.zero_le (x.num.natAbs.log2*x.den.log2^2),Nat.zero_le x.num.natAbs.log2,Nat.zero_le x.den.log2]

def write : List Point → Meter (List Bool)
  | [] => ⟨[false],1⟩
  | a::xs =>
    let x:=rational a.1
    let y:=rational a.2
    let tail:=write xs
    ⟨true::(x.val++y.val++tail.val),x.cost+y.cost+tail.cost+2*(qbits a.1+qbits a.2)+4⟩

theorem write_val (xs : List Point) : (write xs).val=CompletionBudget.tape xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [write,tape,rational_val,ih]

theorem write_bound (xs : List Point) : (write xs).cost≤16*(siteBits xs)^3 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have q:=rational_bound a.1
    have r:=rational_bound a.2
    change _+_+(write xs).cost+2*(qbits a.1+qbits a.2)+4≤16*(1+qbits a.1+qbits a.2+siteBits xs)^3
    generalize qbits a.1=u at *
    generalize qbits a.2=v at *
    generalize siteBits xs=t at *
    nlinarith only [q,r,ih,Nat.zero_le (u^2*t),Nat.zero_le (v^2*t),Nat.zero_le (u*t^2),Nat.zero_le (v*t^2),
      Nat.zero_le (u^2*v),Nat.zero_le (u*v^2),Nat.zero_le (u*v*t),Nat.zero_le (u*t),Nat.zero_le (v*t),
      Nat.zero_le (u*v),Nat.zero_le (u^2),Nat.zero_le (v^2),Nat.zero_le (t^2),Nat.zero_le u,Nat.zero_le v,Nat.zero_le t]

end MostLikelyDelaunay.QueryWire
