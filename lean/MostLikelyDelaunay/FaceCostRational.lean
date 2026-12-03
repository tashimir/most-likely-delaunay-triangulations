-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.FaceCostLanguage

namespace MostLikelyDelaunay.FaceCost

open RationalClearance RationalClearanceBits

def scaled (k : ℕ) : P := .times (.k k) (.plus .var (.k 1))
def powP (p : P) : ℕ → P
  | 0 => .k 1
  | n+1 => .times (powP p n) p

theorem powP_at (p : P) (d n : ℕ) : (powP p d).atN n = (p.atN n)^d := by
  induction d with
  | zero => simp [powP,P.atN]
  | succ d ih => simp [powP,P.atN,ih,pow_succ]

def arithP : P := .times (.k 1000000) (powP (.plus .var (.k 2)) 4)
theorem arithP_at (n : ℕ) : arithP.atN n = 1000000*(n+2)^4 := by
  simp [arithP,P.atN,powP_at]

namespace Code
variable {α β γ : Type} [Width α] [Width β] [Width γ]

def primitive (f : α → β) (k : ℕ) (h : ∀ x, width (f x) ≤ k*(width x+1)) : Code α β :=
  ⟨f,fun x => arithP.atN (width x),.plus (scaled k) arithP,fun x => Nat.add_le_add_right (h x) _⟩

def addOp : Code (ℚ × ℚ) ℚ := primitive (fun x => x.1+x.2) 2 (by
  intro ⟨x,y⟩; have h := widthBound (plus (ratBound x) (ratBound y))
  change width (x+y) ≤ 2*(width x+width y+1+1); omega)
def subOp : Code (ℚ × ℚ) ℚ := primitive (fun x => x.1-x.2) 2 (by
  intro ⟨x,y⟩; have h := widthBound (minus (ratBound x) (ratBound y))
  change width (x-y) ≤ 2*(width x+width y+1+1); omega)
def mulOp : Code (ℚ × ℚ) ℚ := primitive (fun x => x.1*x.2) 2 (by
  intro ⟨x,y⟩; have h := widthBound (times_bound (ratBound x) (ratBound y))
  change width (x*y) ≤ 2*(width x+width y+1+1); omega)
def divOp : Code (ℚ × ℚ) ℚ := primitive (fun x => x.1/x.2) 2 (by
  intro ⟨x,y⟩; have h := widthBound (divide (ratBound x) (ratBound y))
  change width (x/y) ≤ 2*(width x+width y+1+1); omega)
def absOp : Code ℚ ℚ := primitive abs 1 (by
  intro x; rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; omega
  · simp [abs_of_nonpos h,width,height])
def minOp : Code (ℚ × ℚ) ℚ := primitive (fun x => min x.1 x.2) 1 (by
  intro ⟨x,y⟩; change width (min x y) ≤ 1*(width x+width y+1+1)
  rcases min_choice x y with h|h <;> rw [h] <;> omega)

def compareOp (f : ℚ → ℚ → Bool) : Code (ℚ × ℚ) Bool :=
  primitive (fun x => f x.1 x.2) 1 (fun x => by change 1 ≤ 1*(width x+1); omega)

def add (x y : Code α ℚ) := compose addOp (pair x y)
def sub (x y : Code α ℚ) := compose subOp (pair x y)
def mul (x y : Code α ℚ) := compose mulOp (pair x y)
def divQ (x y : Code α ℚ) := compose divOp (pair x y)
def minQ (x y : Code α ℚ) := compose minOp (pair x y)
def absQ (x : Code α ℚ) := compose absOp x
def ltQ (x y : Code α ℚ) := compose (compareOp (fun a b => decide (a<b))) (pair x y)
def leQ (x y : Code α ℚ) := compose (compareOp (fun a b => decide (a≤b))) (pair x y)
def eqQ (x y : Code α ℚ) := compose (compareOp (fun a b => decide (a=b))) (pair x y)

def boolAnd (x y : Code α Bool) : Code α Bool := compose
  (⟨fun p : Bool × Bool => p.1 && p.2,fun _ => 1,.k 2,fun _ => Nat.le_refl 2⟩ : Code _ _) (pair x y)

def ifC (test : Code α Bool) (yes no : Code α β) : Code α β where
  val x := if test.val x then yes.val x else no.val x
  cost x := test.cost x + (if test.val x then yes.cost x else no.cost x) + 1
  cap := .plus (.plus test.cap (.plus yes.cap no.cap)) (.k 1)
  valid x := by
    have ht := test.valid x; have hy := yes.valid x; have hn := no.valid x
    change _ ≤ test.cap.atN _+(yes.cap.atN _+no.cap.atN _)+1
    cases test.val x <;> simp <;> omega

end Code
end MostLikelyDelaunay.FaceCost
