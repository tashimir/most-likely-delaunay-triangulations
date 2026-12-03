-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingChords
import MostLikelyDelaunay.PlaneEmbeddingSize

namespace MostLikelyDelaunay.PlaneEmbeddingMatrixBits

open BitArithmeticWords PlaneEmbeddingXor PlaneEmbeddingTree PlaneEmbeddingChords

def nodeCost (n k : ℕ) := 16*(n+2)*(k+1)

def pair : (t : PlaneEmbeddingTree.Tree n) → Leaf t → Leaf t → Meter (Row n)
  | .leaf,_,_ => ⟨zero n,nodeCost n 1⟩
  | .fork v l r,.inl a,.inl b =>
    let q:=pair l a b
    ⟨q.val,q.cost+nodeCost n (size (.fork v l r))⟩
  | .fork v l r,.inr a,.inr b =>
    let q:=pair r a b
    ⟨q.val,q.cost+nodeCost n (size (.fork v l r))⟩
  | .fork v l r,.inl _,.inr _ => ⟨literal n v true,nodeCost n (size (.fork v l r))⟩
  | .fork v l r,.inr _,.inl _ => ⟨literal n v false,nodeCost n (size (.fork v l r))⟩

private theorem positive (t : PlaneEmbeddingTree.Tree n) : 0<size t := by
  induction t <;> simp only [size] <;> omega

theorem pair_spec (t : PlaneEmbeddingTree.Tree n) (a b : Leaf t) :
    (pair t a b).val=pairRow t a b ∧ (pair t a b).cost≤size t*nodeCost n (size t) := by
  induction t with
  | leaf => simp [pair,pairRow,size]
  | fork v l r hl hr =>
    have L : nodeCost n (size l)≤nodeCost n (size l+size r) := by unfold nodeCost;gcongr;omega
    have R : nodeCost n (size r)≤nodeCost n (size l+size r) := by unfold nodeCost;gcongr;omega
    have lp:=positive l;have rp:=positive r
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        obtain ⟨val,cost⟩:=hl a b
        have j := calc (pair l a b).cost ≤ size l*nodeCost n (size l) := cost
                       _ ≤ size l*nodeCost n (size l+size r) := Nat.mul_le_mul_left _ L
        have k:=Nat.mul_le_mul_right (nodeCost n (size l+size r)) rp
        refine ⟨val,?_⟩
        simp only [pair,size]; nlinarith
      | inr b =>
        refine ⟨rfl,?_⟩
        exact Nat.le_mul_of_pos_left _ (by change 0<size l+size r;omega)
    | inr a =>
      cases b with
      | inl b =>
        refine ⟨rfl,?_⟩
        exact Nat.le_mul_of_pos_left _ (by change 0<size l+size r;omega)
      | inr b =>
        obtain ⟨val,cost⟩:=hr a b
        have j := calc (pair r a b).cost ≤ size r*nodeCost n (size r) := cost
                       _ ≤ size r*nodeCost n (size l+size r) := Nat.mul_le_mul_left _ R
        have k:=Nat.mul_le_mul_right (nodeCost n (size l+size r)) lp
        refine ⟨val,?_⟩
        simp only [pair,size]; nlinarith

def rowRun (t : PlaneEmbeddingTree.Tree n) (e h : Chord t) : Meter (Row n) :=
  let a:=pair t e.1 h.1
  let b:=pair t e.2 h.1
  let c:=pair t e.1 h.2
  let d:=pair t e.2 h.2
  ⟨plus n (plus n a.val b.val) (plus n c.val d.val),a.cost+b.cost+c.cost+d.cost+12*(n+1)⟩

def rowBound (n size : ℕ) := 4*size*nodeCost n size+12*(n+1)

theorem row_spec (t : PlaneEmbeddingTree.Tree n) (e h : Chord t) :
    (rowRun t e h).val=equation t e h ∧ (rowRun t e h).cost≤rowBound n (size t) := by
  have a:=pair_spec t e.1 h.1;have b:=pair_spec t e.2 h.1
  have c:=pair_spec t e.1 h.2;have d:=pair_spec t e.2 h.2
  refine ⟨by simp only [rowRun,a.1,b.1,c.1,d.1,equation],?_⟩
  simp only [rowRun,rowBound];nlinarith [a.2,b.2,c.2,d.2]

def rows (t : PlaneEmbeddingTree.Tree n) (e : Chord t) : List (Chord t) → Meter (List (Row n))
  | [] => ⟨[],1⟩
  | h::hs =>
    let r:=rowRun t e h
    let rest:=rows t e hs
    ⟨r.val::rest.val,r.cost+rest.cost+2*(n+2)⟩

theorem rows_spec (t : PlaneEmbeddingTree.Tree n) (e : Chord t) (es : List (Chord t)) :
    (rows t e es).val=es.map (equation t e) ∧
    (rows t e es).cost≤1+es.length*(rowBound n (size t)+2*(n+2)) := by
  induction es with
  | nil => simp [rows]
  | cons h es ih =>
    have r:=row_spec t e h
    exact ⟨by simp only [rows,r.1,ih.1,List.map_cons],by dsimp only [rows,List.length_cons];nlinarith [r.2,ih.2]⟩

def assemble (t : PlaneEmbeddingTree.Tree n) : List (Chord t) → Meter (List (Row n))
  | [] => ⟨[],1⟩
  | e::es =>
    let a:=rows t e es
    let b:=assemble t es
    ⟨a.val++b.val,a.cost+b.cost+(n+2)*(es.length+1)⟩

theorem assembled (t : PlaneEmbeddingTree.Tree n) (cs : List (Chord t)) :
    (assemble t cs).val=matrix t cs ∧
    (assemble t cs).cost≤(cs.length+1)^2*(rowBound n (size t)+8*(n+2)) := by
  induction cs with
  | nil => simp [assemble,matrix,rowBound,nodeCost];omega
  | cons e es ih =>
    have p:=rows_spec t e es
    refine ⟨by simp only [assemble,p.1,ih.1,matrix],?_⟩
    dsimp only [assemble,List.length_cons]
    nlinarith [p.2,ih.2]

end MostLikelyDelaunay.PlaneEmbeddingMatrixBits
