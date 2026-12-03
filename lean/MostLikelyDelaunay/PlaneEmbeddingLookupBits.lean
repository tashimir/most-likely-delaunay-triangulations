-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingBuildBits

namespace MostLikelyDelaunay.PlaneEmbeddingLookupBits

open BitArithmeticWords PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingTree
  PlaneEmbeddingSpliceBits GridForest

def locateRun (d : Port n) : (b : Branch (Fin n) (Port n)) → Meter (Option (Leaf (shape b)))
  | .tip a =>
    let e:=checkPorts d a
    ⟨if e.val then some () else none,e.cost+4⟩
  | .node v l r =>
    let a:=locateRun d l
    let scan:=charge n (tokens (.node v l r))
    match a.val with
    | some i => ⟨some (.inl i),a.cost+scan⟩
    | none =>
      let b:=locateRun d r
      ⟨b.val.map Sum.inr,a.cost+b.cost+scan⟩

theorem locates (d : Port n) (b : Branch (Fin n) (Port n)) :
    (locateRun d b).val=locate d b ∧ (locateRun d b).cost≤tokens b*charge n (tokens b) := by
  induction b with
  | tip a =>
    obtain ⟨v,c⟩:=checkPorts_spec d a
    simp only [locateRun,locate,v,decide_eq_true_eq,tokens,one_mul,true_and,charge]
    omega
  | node v l r hl hr =>
    let t:=tokens (.node v l r)
    let C:=charge n t
    have lc : (locateRun d l).cost≤tokens l*C :=
      hl.2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by change tokens l+1≤(1+tokens l+tokens r)+1;omega)))
    have rc : (locateRun d r).cost≤tokens r*C :=
      hr.2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by change tokens r+1≤(1+tokens l+tokens r)+1;omega)))
    cases h : (locateRun d l).val with
    | some i =>
      simp only [locateRun,locate,←hl.1,h,true_and]
      change _+C≤(1+tokens l+tokens r)*C
      nlinarith [Nat.zero_le (tokens r*C)]
    | none =>
      simp only [locateRun,locate,←hl.1,h,hr.1,true_and]
      change _+_+C≤(1+tokens l+tokens r)*C
      nlinarith

def pointRun (P : Component n) (d : Port n) : Meter (Option (Leaf (rooted P))) :=
  let l:=locateRun d P.1
  let r:=locateRun d P.2
  ⟨match l.val with
    | some a => some (.inl a)
    | none => r.val.map Sum.inr,l.cost+r.cost+8⟩

theorem point_spec (P : Component n) (d : Port n) :
    (pointRun P d).val=point P d ∧
    (pointRun P d).cost≤(tokens P.1+tokens P.2)*charge n (tokens P.1+tokens P.2)+8 := by
  have l:=locates d P.1;have r:=locates d P.2
  refine ⟨by simp only [pointRun,point,l.1,r.1];rfl,?_⟩
  have LC : charge n (tokens P.1)≤charge n (tokens P.1+tokens P.2) := by unfold charge;gcongr;omega
  have RC : charge n (tokens P.2)≤charge n (tokens P.1+tokens P.2) := by unfold charge;gcongr;omega
  have a:= l.2.trans (Nat.mul_le_mul_left _ LC)
  have b:= r.2.trans (Nat.mul_le_mul_left _ RC)
  dsimp only [pointRun];nlinarith

theorem point_bits (es : Edges (Fin n)) (v : Fin n) (P : Component n) (h : (blocks es)[v]=some P) (d : Port n) :
    (pointRun P d).cost≤256*(n+2)^3 := by
  have size:=PlaneEmbeddingSize.component_size _ _ _ h
  have c:=(point_spec P d).2
  simp only [nodes,Multiset.card_add] at size
  simp only [token_count,charge] at c
  have lim : 2*(vertices P.1).card+1+(2*(vertices P.2).card+1)≤2*(n+1) := by omega
  have B := Nat.mul_le_mul lim (Nat.mul_le_mul_left (16*(n+1)) (Nat.succ_le_succ lim))
  nlinarith

def pair (P : Component n) (e : Port n) : Meter (Option (PlaneEmbeddingChords.Chord (rooted P))) :=
  let a:=pointRun P e
  let b:=pointRun P e.swap
  ⟨(do let i←a.val; let j←b.val;pure (i,j)),a.cost+b.cost+2*(n+2)⟩

def list (P : Component n) : Edges (Fin n) → Meter (List (PlaneEmbeddingChords.Chord (rooted P)))
  | [] => ⟨[],1⟩
  | e::es =>
    let c:=pair P e
    let rest:=list P es
    ⟨match c.val with | none => rest.val | some x => x::rest.val,c.cost+rest.cost+4*(n+2)⟩

theorem lists (es : Edges (Fin n)) (v : Fin n) (P : Component n) (h : (blocks es)[v]=some P) (g : Edges (Fin n)) :
    (list P g).val=g.filterMap (chord P) ∧ (list P g).cost≤1+g.length*(520*(n+2)^3) := by
  induction g with
  | nil => simp [list]
  | cons e g ih =>
    have val : (pair P e).val=chord P e := by simp only [pair,chord,(point_spec ..).1]
    have a:=point_bits es v P h e
    have b:=point_bits es v P h e.swap
    refine ⟨?_,?_⟩
    · simp only [list,val,ih.1,List.filterMap_cons]
      cases chord P e <;> rfl
    · have ht:=ih.2
      simp only [list,pair,List.length_cons]
      ring_nf at a b ht ⊢
      omega

end MostLikelyDelaunay.PlaneEmbeddingLookupBits
