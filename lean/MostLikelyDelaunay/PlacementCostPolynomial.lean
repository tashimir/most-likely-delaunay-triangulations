-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.PlacementCost

namespace MostLikelyDelaunay.PlacementCost

inductive BoundExpr where
  | const (c : ℕ)
  | sites
  | width
  | sum (f g : BoundExpr)
  | product (f g : BoundExpr)
  | power (f : BoundExpr) (k : ℕ)

namespace BoundExpr

instance (n : ℕ) : OfNat BoundExpr n := ⟨const n⟩
instance : Add BoundExpr := ⟨sum⟩
instance : Mul BoundExpr := ⟨product⟩
instance : HPow BoundExpr ℕ BoundExpr := ⟨power⟩

def eval : BoundExpr → ℕ → ℕ → ℕ
  | .const c,_,_ => c
  | .sites,n,_ => n
  | .width,_,B => B
  | .sum f g,n,B => eval f n B + eval g n B
  | .product f g,n,B => eval f n B * eval g n B
  | .power f k,n,B => (eval f n B)^k

theorem polynomial (f : BoundExpr) : ∃ A e : ℕ, ∀ n B : ℕ, eval f n B ≤ A*(1+n+B)^e := by
  induction f with
  | const c => exact ⟨c,0,fun _ _ => by simp [eval]⟩
  | sites => exact ⟨1,1,fun _ _ => by simp [eval]; omega⟩
  | width => exact ⟨1,1,fun _ _ => by simp [eval]⟩
  | sum f g hf hg =>
    obtain ⟨a,i,hi⟩ := hf
    obtain ⟨b,j,hj⟩ := hg
    refine ⟨a+b,i+j,fun n B => ?_⟩
    have pos : 0<1+n+B := by omega
    have pi := Nat.pow_le_pow_right pos (Nat.le_add_right i j)
    have pj := Nat.pow_le_pow_right pos (Nat.le_add_left j i)
    unfold eval
    rw [Nat.add_mul]
    exact Nat.add_le_add ((hi n B).trans (Nat.mul_le_mul_left a pi))
      ((hj n B).trans (Nat.mul_le_mul_left b pj))
  | product f g hf hg =>
    obtain ⟨a,i,hi⟩ := hf
    obtain ⟨b,j,hj⟩ := hg
    refine ⟨a*b,i+j,fun n B => ?_⟩
    have w := Nat.mul_le_mul (hi n B) (hj n B)
    simpa only [eval,pow_add,mul_mul_mul_comm a _ b _] using w
  | power f k ih =>
    obtain ⟨a,i,h⟩ := ih
    refine ⟨a^k,i*k,fun n B => ?_⟩
    have w := Nat.pow_le_pow_left (h n B) k
    simpa only [eval,mul_pow,pow_mul] using w

end BoundExpr

def budgetFormula : BoundExpr :=
  let n := BoundExpr.sites
  let B := BoundExpr.width
  let tick := fun (u : BoundExpr) => 1000000*(u+2)^4
  let scan := fun (a c : BoundExpr) => 1+a*(c+1)
  let count := 1+n*(scan n (2*tick (B+1)+1)+tick (n+2)+1)
  let k := n^3+1
  let point := 20*tick (7*(B+k+3)+1)+1
  let grid := scan k (scan k point)+(k+1)^2*tick (k+2)+1
  let s := B+B+2*(k+1)+1
  let t := 200*(tick (100*(s+1)+1)+1)
  let fresh := scan n t+scan n (scan n t)+scan n (scan n (scan n t))+2
  count+grid+scan (k^2) fresh+5*tick (k+2)+1

theorem budget_polynomial : ∃ A e : ℕ, ∀ n B : ℕ, budget n B ≤ A*(1+n+B)^e :=
  budgetFormula.polynomial

end MostLikelyDelaunay.PlacementCost
