-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingSpliceBits

namespace MostLikelyDelaunay.PlaneEmbeddingKeys

open BitArithmeticWords PlaneEmbeddingSpliceBits GridForest

def walk (x : Fin n) : Edges (Fin n) → Meter (Fin n)
  | [] => ⟨x,n+1⟩
  | (a,b)::es =>
    let t:=walk x es
    let c:=PlaneEmbeddingSpliceBits.compare t.val a
    ⟨if c.val then b else t.val,t.cost+c.cost+n+3⟩

theorem walk_spec (x : Fin n) (es : Edges (Fin n)) :
    (walk x es).val=representative es x ∧ (walk x es).cost≤(es.length+1)*(6*n+9) := by
  induction es with
  | nil => simp [walk,representative];omega
  | cons e es ih =>
    obtain ⟨a,b⟩:=e
    obtain ⟨cv,cc⟩:=compare_spec (walk x es).val a
    constructor
    · simp only [walk,cv,decide_eq_true_eq]
      rw [ih.1];rfl
    · dsimp only [walk,List.length_cons]; nlinarith [ih.2]

def split : Edges (Fin n) → Meter (Output (Fin n))
  | [] => ⟨⟨[],[],[]⟩,3⟩
  | e::es =>
    let p:=split es
    let a:=walk e.1 p.val.rules
    let b:=walk e.2 p.val.rules
    let c:=PlaneEmbeddingSpliceBits.compare a.val b.val
    let z:=if c.val then ⟨p.val.rules,p.val.tree,e::p.val.chords⟩
           else ⟨(a.val,b.val)::p.val.rules,e::p.val.tree,p.val.chords⟩
    ⟨z,p.cost+a.cost+b.cost+c.cost+8*(n+1)+12⟩

theorem split_spec (es : Edges (Fin n)) :
    (split es).val=splitEdges es ∧ (split es).val.rules.length≤es.length ∧
    (split es).cost≤(es.length+1)^2*(30*n+50) := by
  induction es with
  | nil => simp [split,splitEdges]
  | cons e es ih =>
    let p:=split es
    let a:=walk e.1 p.val.rules
    let b:=walk e.2 p.val.rules
    obtain ⟨hv,hr,ht⟩ := ih
    obtain ⟨av,ac⟩:=walk_spec e.1 p.val.rules
    obtain ⟨bv,bc⟩:=walk_spec e.2 p.val.rules
    obtain ⟨cv,cc⟩:=compare_spec a.val b.val
    have lim := Nat.mul_le_mul_right (6*n+9) (Nat.succ_le_succ hr)
    have t : p.cost+a.cost+b.cost+(PlaneEmbeddingSpliceBits.compare a.val b.val).cost+8*(n+1)+12≤(es.length+1+1)^2*(30*n+50) := by
      change (p.val.rules.length+1)*(6*n+9)≤(es.length+1)*(6*n+9) at lim
      change p.cost≤(es.length+1)^2*(30*n+50) at ht
      change a.cost≤(p.val.rules.length+1)*(6*n+9) at ac
      change b.cost≤(p.val.rules.length+1)*(6*n+9) at bc
      nlinarith
    refine ⟨?_,?_,t⟩
    · dsimp only [split]
      change (if (PlaneEmbeddingSpliceBits.compare a.val b.val).val then _ else _) = _
      simp only [cv,decide_eq_true_eq]
      change (if (walk e.1 p.val.rules).val=(walk e.2 p.val.rules).val then _ else _)=_
      simp only [p,hv,splitEdges]
      rw [(walk_spec e.1 (splitEdges es).rules).1,(walk_spec e.2 (splitEdges es).rules).1]
    · dsimp only [split,List.length_cons]
      split <;> simp only [List.length_cons] <;> omega

end MostLikelyDelaunay.PlaneEmbeddingKeys
