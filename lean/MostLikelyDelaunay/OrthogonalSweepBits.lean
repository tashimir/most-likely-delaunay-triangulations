-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.OrthogonalSweepDrawing

namespace MostLikelyDelaunay.OrthogonalSweepBits

open OrthogonalSweep BitArithmeticWords

def sameWord (w a b : ℕ) : Meter Bool :=
  let t := ripple true w a b 1
  ⟨decide (t.val.2=1 ∧ t.val.1=0),t.cost+3*w+6⟩

theorem same_exact {w a b : ℕ} (ha : a<2^w) (hb : b<2^w) :
    (sameWord w a b).val=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameWord,decide_eq_true_eq]
  have ⟨le,diff⟩ := compare_sub w a b ha hb
  constructor
  · rintro ⟨carry,zero⟩
    have h := le.mp carry
    have := diff h
    omega
  · rintro rfl; exact ⟨le.mpr le_rfl,(diff le_rfl).trans (by omega)⟩

private theorem same_cost (w a b : ℕ) : (sameWord w a b).cost=27*w+8 := by
  simp [sameWord,ripple_cost]; omega

def cutBits {m} (w : ℕ) (wanted all : List (Fin m)) : Meter (List (Fin m) × List (Fin m)) :=
  match wanted,all with
  | [],all => ⟨([],all),2⟩
  | _::_,[] => ⟨([],[]),2⟩
  | a::as,b::bs =>
    let q := sameWord w a.val b.val
    let tail := cutBits w (if q.val then as else a::as) bs
    ⟨(b::tail.val.1,tail.val.2),q.cost+tail.cost+4*w+8⟩

theorem cut_exact {m w} (labels : m≤2^w) (wanted all : List (Fin m)) :
    (cutBits w wanted all).val=cut wanted all ∧ (cutBits w wanted all).cost≤all.length*(31*w+16)+2 := by
  induction all generalizing wanted with
  | nil => cases wanted <;> simp [cutBits,cut]
  | cons b bs ih =>
    cases wanted with
    | nil => simp [cutBits,cut]
    | cons a as =>
      have q := same_exact (a.isLt.trans_le labels) (b.isLt.trans_le labels)
      have equiv : a.val=b.val ↔ a=b := Fin.ext_iff.symm
      simp only [equiv] at q
      have ⟨ok,le⟩ := ih (if a=b then as else a::as)
      simp only [cutBits,q,decide_eq_true_eq,cut,ok,same_cost,List.length_cons,Nat.add_mul,one_mul]
      exact ⟨trivial,by omega⟩

def runOrder {m} (w : ℕ) (edges : List (Fin m)) : List (Event (Fin m)) → Meter (List (Fin m))
  | [] => ⟨edges,(edges.length+1)*(w+1)⟩
  | v::vs =>
    let c := cutBits w (v.west++v.incoming) edges
    let next := c.val.1++(v.outgoing++c.val.2)
    let rest := runOrder w next vs
    ⟨rest.val,rest.cost+c.cost+(edges.length+v.west.length+v.incoming.length+v.outgoing.length+1)*(4*w+8)⟩

theorem runOrder_exact {m w} (labels : m≤2^w) (edges : List (Fin m)) (ev : List (Event (Fin m))) :
    (runOrder w edges ev).val=columns edges ev ∧ (runOrder w edges ev).cost≤sweepWork (4*w+8) edges.length ev := by
  induction ev generalizing edges with
  | nil =>
    refine ⟨rfl,?_⟩
    change (edges.length+1)*(w+1) ≤ (edges.length+1)*(4*w+8+1)
    exact Nat.mul_le_mul_left _ (by omega)
  | cons v vs ih =>
    obtain ⟨ceq,cc⟩ := cut_exact labels (v.west++v.incoming) edges
    have ⟨ihv,ihc⟩ := ih (insert v edges)
    simp only [runOrder,ceq]
    change (runOrder w (insert v edges) vs).val=_ ∧
      (runOrder w (insert v edges) vs).cost+_+_ ≤ _
    rw [ihv]; constructor
    · rfl
    · rw [insert_size] at ihc
      have more : (cutBits w (v.west++v.incoming) edges).cost+
          (edges.length+v.west.length+v.incoming.length+v.outgoing.length+1)*(4*w+8) ≤
          20*(1+edges.length+v.west.length+v.incoming.length+v.outgoing.length)*(4*w+8+1) := by
        set k := 1+edges.length+v.west.length+v.incoming.length+v.outgoing.length
        have h : edges.length≤k := by dsimp [k]; omega
        have pos : 1≤k := by dsimp [k]; omega
        have hm := Nat.mul_le_mul_right (31*w+16) h
        have h' : edges.length+v.west.length+v.incoming.length+v.outgoing.length+1=k := by dsimp [k]; omega
        rw [h']
        nlinarith only [cc,hm,pos,Nat.zero_le (k*w)]
      change _ ≤ _+sweepWork _ (edges.length+v.outgoing.length) vs
      omega

def indexBits {m} (w : ℕ) (e : Fin m) : List (Fin m) → Meter ℕ
  | [] => ⟨0,2⟩
  | a::as =>
    let q := sameWord w a.val e.val
    if q.val then ⟨0,q.cost+2⟩ else
      let t := indexBits w e as
      let i := ripple false w t.val 1 0
      ⟨i.val.1,t.cost+i.cost+q.cost+8⟩

theorem index_exact {m w} (labels : m≤2^w) (e : Fin m) (all : List (Fin m)) (len : all.length<2^w) :
    (indexBits w e all).val=all.idxOf e ∧ (indexBits w e all).cost≤all.length*(51*w+18)+2 := by
  induction all with
  | nil => simp [indexBits]
  | cons a as ih =>
    have bound : as.length+1<2^w := len
    obtain ⟨value,time⟩ := ih (by omega)
    have eq := same_exact (a.isLt.trans_le labels) (e.isLt.trans_le labels)
    have finEq : a.val=e.val ↔ a=e := Fin.ext_iff.symm
    simp only [finEq] at eq
    by_cases h : a=e
    · subst e
      have self : (sameWord w a.val a.val).val=true := (same_exact (a.isLt.trans_le labels) (a.isLt.trans_le labels)).trans (by simp)
      simp only [indexBits,self,↓reduceIte,same_cost,List.idxOf_cons_self,List.length_cons,Nat.add_mul,one_mul]
      exact ⟨trivial,by omega⟩
    · have wide : as.idxOf e+1 < 2^w := by have := List.idxOf_le_length (a:=e) (l:=as); omega
      simp only [indexBits,eq,h,decide_false,Bool.false_eq_true,↓reduceIte,value,add_exact w _ _ wide,
        ripple_cost,same_cost,List.idxOf_cons,beq_iff_eq,List.length_cons,Nat.add_mul,one_mul]
      exact ⟨trivial,by omega⟩

end MostLikelyDelaunay.OrthogonalSweepBits
