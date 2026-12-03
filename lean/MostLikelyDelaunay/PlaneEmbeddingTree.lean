-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingXor

namespace MostLikelyDelaunay.PlaneEmbeddingTree

open PlaneEmbeddingXor

def readBit : (n : ℕ) → Row n → Fin n → Bool
  | 0,_,i => Fin.elim0 i
  | n+1,x,i => Fin.cases x.1 (readBit n x.2) i

def constant : (n : ℕ) → Bool → Row n
  | 0,c => c
  | n+1,c => (false,constant n c)

theorem eval_constant (n : ℕ) (c : Bool) (x : Row n) : eval n (constant n c) x=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [constant,eval,ih]

def literal : (n : ℕ) → Fin n → Bool → Row n
  | 0,i,_ => Fin.elim0 i
  | n+1,i,c => Fin.cases (true,constant n c) (fun j => (false,literal n j c)) i

theorem eval_literal (n : ℕ) (i : Fin n) (c : Bool) (x : Row n) :
    eval n (literal n i c) x = xor (readBit n x i) c := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change xor (true && x.1) (eval n (constant n c) x.2)=xor x.1 c
      rw [eval_constant,Bool.true_and]
    | succ j =>
      change xor (false && x.1) (eval n (literal n j c) x.2)=xor (readBit n x.2 j) c
      simp [ih]

inductive Tree (n : ℕ)
  | leaf
  | fork (rotation : Fin n) (left right : Tree n)

def Leaf : Tree n → Type
  | .leaf => Unit
  | .fork _ l r => Sum (Leaf l) (Leaf r)

def size : Tree n → ℕ
  | .leaf => 1
  | .fork _ l r => size l + size r

def position (x : Row n) : (t : Tree n) → Leaf t → ℕ
  | .leaf,_ => 0
  | .fork v l r,.inl a => (if readBit n x v then size r else 0) + position x l a
  | .fork v l r,.inr b => (if readBit n x v then 0 else size l) + position x r b

theorem position_lt (x : Row n) (t : Tree n) (a : Leaf t) : position x t a < size t := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | fork v l r ihl ihr =>
    cases a with
    | inl a => have h := ihl a; simp only [size,position]; split <;> omega
    | inr b => have h := ihr b; simp only [size,position]; split <;> omega

def pairRow : (t : Tree n) → Leaf t → Leaf t → Row n
  | .leaf,_,_ => zero n
  | .fork _ l _,.inl a,.inl b => pairRow l a b
  | .fork _ _ r,.inr a,.inr b => pairRow r a b
  | .fork v _ _,.inl _,.inr _ => literal n v true
  | .fork v _ _,.inr _,.inl _ => literal n v false

theorem eval_pair (x : Row n) (t : Tree n) (a b : Leaf t) :
    eval n (pairRow t a b) x = decide (position x t a < position x t b) := by
  induction t with
  | leaf => simp [pairRow,position,eval_zero]
  | fork v l r ihl ihr =>
    cases a with
    | inl a =>
      cases b with
      | inl b => simpa [pairRow,position] using ihl a b
      | inr b =>
        have ha := position_lt x l a
        have hb := position_lt x r b
        cases h : readBit n x v <;> simp [pairRow,position,eval_literal,h] <;> omega
    | inr a =>
      cases b with
      | inl b =>
        have ha := position_lt x r a
        have hb := position_lt x l b
        cases h : readBit n x v <;> simp [pairRow,position,eval_literal,h] <;> omega
      | inr b => simpa [pairRow,position] using ihr a b

theorem position_injective (x : Row n) (t : Tree n) : Function.Injective (position x t) := by
  induction t with
  | leaf => intro a b _; exact @Subsingleton.elim Unit _ a b
  | fork v l r ihl ihr =>
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (ihl (Nat.add_left_cancel h))
      | inr b =>
        have ha := position_lt x l a
        have hb := position_lt x r b
        cases hh : readBit n x v <;> simp [position,hh] at h <;> omega
    | inr a =>
      cases b with
      | inl b =>
        have ha := position_lt x r a
        have hb := position_lt x l b
        cases hh : readBit n x v <;> simp [position,hh] at h <;> omega
      | inr b => exact congrArg Sum.inr (ihr (Nat.add_left_cancel h))

end MostLikelyDelaunay.PlaneEmbeddingTree
