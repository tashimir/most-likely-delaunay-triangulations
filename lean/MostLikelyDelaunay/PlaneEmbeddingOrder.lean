-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingTopology

namespace MostLikelyDelaunay.PlaneEmbeddingOrder

open PlaneEmbeddingXor PlaneEmbeddingTree PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput

def neighbour : Branch (Fin n) (Port n) → Fin n
  | .tip d => d.2
  | .node v _ _ => v

def trace (x : Row (n+1)) : Branch (Fin n) (Port n) → List (Port n)
  | .tip d => [d]
  | .node v l r =>
    if readBit _ x v.castSucc then trace x r ++ trace x l else trace x l ++ trace x r

def perimeter (x : Row (n+1)) (P : Component n) : List (Port n) :=
  if readBit _ x (Fin.last n) then trace x P.2 ++ trace x P.1 else trace x P.1 ++ trace x P.2

private theorem len (x : Row (n+1)) (b : Branch (Fin n) (Port n)) :
    (trace x b).length=size (shape b) := by
  induction b with
  | tip a => rfl
  | node v l r hl hr =>
    simp only [trace,shape,size]
    split <;> simp [hl,hr,Nat.add_comm]

theorem branch_at (x : Row (n+1)) (b : Branch (Fin n) (Port n)) (i : Leaf (shape b)) :
    (trace x b)[position x (shape b) i]?=some (name b i) := by
  induction b with
  | tip a => rfl
  | node v l r hl hr =>
    cases i with
    | inl i =>
      have h : position x (shape l) i<(trace x l).length := (len x l).symm ▸ position_lt ..
      cases eq : readBit _ x v.castSucc
      · simpa [trace,shape,position,eq,name,List.getElem?_append_left h] using hl i
      · simpa [trace,shape,position,eq,name,←len x r,List.getElem?_append_right] using hl i
    | inr i =>
      have h : position x (shape r) i<(trace x r).length := (len x r).symm ▸ position_lt ..
      cases eq : readBit _ x v.castSucc
      · simpa [trace,shape,position,eq,name,←len x l,List.getElem?_append_right] using hr i
      · simpa [trace,shape,position,eq,name,List.getElem?_append_left h] using hr i

theorem at_position (x : Row (n+1)) (P : Component n) (i : Leaf (rooted P)) :
    (perimeter x P)[position x (rooted P) i]?=some (portName P i) := by
  cases i with
  | inl i =>
    have h : position x (shape P.1) i<(trace x P.1).length := (len x _).symm ▸ position_lt ..
    cases eq : readBit _ x (Fin.last n)
    · simpa [perimeter,rooted,position,eq,portName,List.getElem?_append_left h] using branch_at x _ i
    · simpa [perimeter,rooted,position,eq,portName,←len x P.2,List.getElem?_append_right] using branch_at x _ i
  | inr i =>
    have h : position x (shape P.2) i<(trace x P.2).length := (len x _).symm ▸ position_lt ..
    cases eq : readBit _ x (Fin.last n)
    · simpa [perimeter,rooted,position,eq,portName,←len x P.1,List.getElem?_append_right] using branch_at x _ i
    · simpa [perimeter,rooted,position,eq,portName,List.getElem?_append_left h] using branch_at x _ i

inductive Walk (face : Port n → F) : F → List (Port n) → F → Prop
  | nil (c : F) : Walk face c [] c
  | cons (d : Port n) (ds : List (Port n)) (c : F) : Walk face (face d.swap) ds c →
    Walk face (face d) (d::ds) c

theorem Walk.append {face : Port n → F} {a b c : F} {ds es}
    (h : Walk face a ds b) (j : Walk face b es c) : Walk face a (ds++es) c := by
  induction h with
  | nil _ => exact j
  | cons d ds q _ ih => exact .cons d _ _ (ih j)

def turns (face : Port n → F) (v p a b : Fin n) : Prop :=
  face (p,v)=face (v,a) ∧ face (a,v)=face (v,b) ∧ face (b,v)=face (v,p)

def Fits (face : Port n → F) (x : Row (n+1)) (p : Fin n) :
    Branch (Fin n) (Port n) → Prop
  | .tip d => d.1=p
  | .node v l r =>
    (if readBit _ x v.castSucc then turns face v p (neighbour r) (neighbour l)
     else turns face v p (neighbour l) (neighbour r)) ∧ Fits face x v l ∧ Fits face x v r

theorem branch_walk (face : Port n → F) (x : Row (n+1)) (p : Fin n)
    (b : Branch (Fin n) (Port n)) (ok : Fits face x p b) :
    Walk face (face (p,neighbour b)) (trace x b) (face (neighbour b,p)) := by
  induction b generalizing p with
  | tip d =>
    obtain ⟨u,v⟩:=d
    change u=p at ok
    subst u; exact .cons (p,v) [] _ (.nil _)
  | node v l r hl hr =>
    obtain ⟨here,lok,rok⟩:=ok
    have a:=hl _ lok
    have b:=hr _ rok
    cases eq : readBit _ x v.castSucc
    · simp only [eq,Bool.false_eq_true,ite_false] at here
      obtain ⟨i,j,k⟩:=here
      simp only [neighbour,trace,eq,Bool.false_eq_true,ite_false]
      rw [i,←k]
      exact a.append (j ▸ b)
    · simp only [eq,ite_true] at here
      obtain ⟨i,j,k⟩:=here
      simp only [neighbour,trace,eq,ite_true]
      rw [i,←k]
      exact b.append (j ▸ a)

theorem closed_perimeter (face : Port n → F) (x : Row (n+1)) (P : Component n)
    (L : Fits face x (neighbour P.2) P.1) (R : Fits face x (neighbour P.1) P.2) :
    ∃ c,Walk face c (perimeter x P) c := by
  have l := branch_walk _ _ _ _ L
  have r := branch_walk _ _ _ _ R
  unfold perimeter
  split
  · exact ⟨_,r.append l⟩
  · exact ⟨_,l.append r⟩

end MostLikelyDelaunay.PlaneEmbeddingOrder
