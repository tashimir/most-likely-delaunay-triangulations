-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.DictPrimitives

namespace MostLikelyDelaunay.DictScan
open FaceCost FaceCost.Code GridCurves DictPrimitives BitArithmeticWords
open scoped DictPrimitives

def scan (p : Point) : List Point → Meter ℕ
  | [] => ⟨0,1⟩
  | y::ys =>
    let same:=pointEq.val (y,p)
    let compare:=pointEq.cost (y,p)
    if same then ⟨0,compare+2⟩ else
      let rest:=scan p ys
      ⟨rest.val+1,compare+rest.cost+2*rest.val.bits.length+5⟩

theorem value (p : Point) (ys : List Point) : (scan p ys).val=ys.idxOf p := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x=p
    · subst x;simp [scan,pointEq_val]
    · simp [scan,pointEq_val,e,ih]

private theorem work (p : Point) (xs : List Point) (W : ℕ) (bound : width (xs,p)≤W) :
    (scan p xs).cost≤(xs.length+1)*(pointEq.cap.atN W+6*(W+2)) := by
  induction xs with
  | nil => change 1≤(0+1)*_;omega
  | cons x xs ih =>
    have w : width (xs,p)≤W := by
      change width x+1+width xs+width p+1≤W at bound
      change width xs+width p+1≤W;omega
    have wx : width (x,p)≤W := by
      change width x+1+width xs+width p+1≤W at bound
      change width x+width p+1≤W;omega
    have com:=(Nat.le_add_left (pointEq.cost (x,p)) (width (pointEq.val (x,p)))).trans
      ((pointEq.valid (x,p)).trans (pointEq.cap.monotone wx))
    have lower:=ih w
    have bits : (scan p xs).val.bits.length≤W := by
      rw [value]; have h:=bits_bound (xs.idxOf p)
      have l:=List.idxOf_le_length (l:=xs) (a:=p)
      have := length_le_width xs
      change width xs+width p+1≤W at w;omega
    dsimp only [scan]
    split
    · change pointEq.cost (x,p)+2≤(xs.length+1+1)*(pointEq.cap.atN W+6*(W+2))
      rw [Nat.add_mul,Nat.one_mul];omega
    · change pointEq.cost (x,p)+(scan p xs).cost+2*(scan p xs).val.bits.length+5≤(xs.length+1+1)*(pointEq.cap.atN W+6*(W+2))
      rw [Nat.add_mul,Nat.one_mul];omega

theorem certified (p : Point) (xs : List Point) :
    (scan p xs).val=indexC.val (xs,p) ∧ (scan p xs).cost ≤ indexC.cost (xs,p) :=
  ⟨value p xs,work p xs _ le_rfl⟩

end MostLikelyDelaunay.DictScan
