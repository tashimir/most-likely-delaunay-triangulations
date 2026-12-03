-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingLookupBits
import MostLikelyDelaunay.PlaneEmbeddingMatrixBits
import MostLikelyDelaunay.PlaneEmbeddingHandshake

namespace MostLikelyDelaunay.PlaneEmbeddingCost

open BitArithmeticWords PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput
  PlaneEmbeddingTree PlaneEmbeddingChords PlaneEmbeddingXor GridForest

def chooseEdges (rs : Edges (Fin n)) (v : Fin n) : Edges (Fin n) → Meter (Edges (Fin n))
  | [] => ⟨[],1⟩
  | e::es =>
    let a:=PlaneEmbeddingKeys.walk v rs
    let b:=PlaneEmbeddingKeys.walk e.1 rs
    let eq:=PlaneEmbeddingSpliceBits.compare a.val b.val
    let rest:=chooseEdges rs v es
    ⟨if eq.val then e::rest.val else rest.val,rest.cost+a.cost+b.cost+eq.cost+4*(n+2)⟩

theorem choice (rs : Edges (Fin n)) (v : Fin n) (es : Edges (Fin n)) :
    (chooseEdges rs v es).val=es.filter (fun e => representative rs v == representative rs e.1) ∧
    (chooseEdges rs v es).cost≤1+es.length*((rs.length+1)*(12*n+18)+16*(n+2)) := by
  induction es with
  | nil => simp [chooseEdges]
  | cons e es ih =>
    have a:=PlaneEmbeddingKeys.walk_spec v rs
    have b:=PlaneEmbeddingKeys.walk_spec e.1 rs
    have eq:=PlaneEmbeddingSpliceBits.compare_spec (PlaneEmbeddingKeys.walk v rs).val (PlaneEmbeddingKeys.walk e.1 rs).val
    refine ⟨?_,?_⟩
    · simp only [chooseEdges,eq.1,decide_eq_true_eq,List.filter_cons,beq_iff_eq,ih.1]
      rw [a.1,b.1]
    · dsimp only [chooseEdges,List.length_cons]
      nlinarith [a.2,b.2,eq.2,ih.2]

private theorem choice_value (es : Edges (Fin n)) (v : Fin n) :
    (chooseEdges (splitEdges es).rules v (splitEdges es).chords).val=chordList es v := by
  rw [(choice ..).1]
  apply List.filter_congr
  intro e _
  have h := ((correct es).2.2 v e.1).trans ((spanning es ..).symm.trans ((correct (splitEdges es).tree).2.2 v e.1).symm)
  by_cases eq : representative (splitEdges es).rules v=representative (splitEdges es).rules e.1
  · simp [eq,show key (splitEdges es).tree v=key (splitEdges es).tree e.1 from h.mp eq]
  · simp [eq,show key (splitEdges es).tree v≠key (splitEdges es).tree e.1 from fun z => eq (h.mpr z)]

def run (es : Edges (Fin n)) (v : Fin n) : Meter (Option (Row (n+1))) :=
  let f:=PlaneEmbeddingKeys.split es
  let blocks:=PlaneEmbeddingBuildBits.run es f.val.tree
  let cut:=chooseEdges f.val.rules v f.val.chords
  let start:=f.cost+blocks.cost+cut.cost+(n+2)*PlaneEmbeddingBuildBits.slot n+4
  match blocks.val[v] with
  | none => ⟨none,start⟩
  | some P =>
    let q:=PlaneEmbeddingLookupBits.list P cut.val
    let rows:=PlaneEmbeddingMatrixBits.assemble (rooted P) q.val
    let flips:=solve (n+1) rows.val
    ⟨some flips.val,start+q.cost+rows.cost+flips.cost⟩

def budget (n m : ℕ) :=
  (m+1)^2*(30*n+50)+
  (PlaneEmbeddingBuildBits.seedBudget n m+m*PlaneEmbeddingBuildBits.stepBudget n m)+
  (1+m*((m+1)*(12*n+18)+16*(n+2)))+
  (n+2)*PlaneEmbeddingBuildBits.slot n+4+
  (1+m*(520*(n+2)^3))+
  (m+1)^2*(PlaneEmbeddingMatrixBits.rowBound (n+1) (n+2)+8*(n+3))+
  32*(n+2)^2*(m+1)^2

theorem result (es : Edges (Fin n)) (v : Fin n) :
    (run es v).val=(blocks es)[v].map (fun P => (solve (n+1) (matrix (rooted P) (terminalPairs P es v))).val) := by
  have hv := (PlaneEmbeddingKeys.split_spec es).1
  have block := PlaneEmbeddingBuildBits.run_value es (splitEdges es).tree
  have bv : (PlaneEmbeddingBuildBits.run es (PlaneEmbeddingKeys.split es).val.tree).val[v]=(blocks es)[v] := by
    simp only [hv,block,blocks]
  have cv := choice_value es v
  cases h : (blocks es)[v] with
  | none =>
    simp only [run,bv.trans h,Option.map_none]
  | some P =>
    have cl : (chooseEdges (PlaneEmbeddingKeys.split es).val.rules v (PlaneEmbeddingKeys.split es).val.chords).val=chordList es v := by
      simpa only [hv] using cv
    simp only [run,bv.trans h,cl,Option.map_some,(PlaneEmbeddingMatrixBits.assembled ..).1,
      (PlaneEmbeddingLookupBits.lists es v P h _).1,terminalPairs]

theorem cost (es : Edges (Fin n)) (v : Fin n) : (run es v).cost≤budget n es.length := by
  let m:=es.length
  let f:=PlaneEmbeddingKeys.split es
  let blocks':=PlaneEmbeddingBuildBits.run es f.val.tree
  let cut:=chooseEdges f.val.rules v f.val.chords
  have fv : f.val=splitEdges es := (PlaneEmbeddingKeys.split_spec es).1
  have ftime : f.cost≤(m+1)^2*(30*n+50) := (PlaneEmbeddingKeys.split_spec es).2.2
  have rlen : f.val.rules.length≤m := (PlaneEmbeddingKeys.split_spec es).2.1
  have tl := (partition es).length_eq
  simp only [List.length_append] at tl
  have tlen : f.val.tree.length≤m := by rw [fv];dsimp [m];omega
  have clen : f.val.chords.length≤m := by rw [fv];dsimp [m];omega
  have bt : blocks'.cost≤PlaneEmbeddingBuildBits.seedBudget n m+m*PlaneEmbeddingBuildBits.stepBudget n m := by
    have k := PlaneEmbeddingBuildBits.run_limit es f.val.tree (fv ▸ (correct es).1)
    apply k.trans
    unfold PlaneEmbeddingBuildBits.stepBudget
    gcongr
  have ct : cut.cost≤1+m*((m+1)*(12*n+18)+16*(n+2)) := by
    apply (choice ..).2.trans
    gcongr
  have bval : blocks'.val=blocks es := by simp [blocks',fv,PlaneEmbeddingBuildBits.run_value,blocks]
  have cval : cut.val=chordList es v := by simp [cut,fv,choice_value]
  have cutlen : (chordList es v).length≤m :=
    (List.length_filter_le ..).trans (by simpa only [fv] using clen)
  dsimp only [run]
  have bh : blocks'.val[v]=(blocks es)[v] := congrArg (fun z : Vector (Option (Component n)) n => z[v]) bval
  rw [bh]
  cases h : (blocks es)[v] with
  | none =>
    change f.cost+blocks'.cost+cut.cost+(n+2)*PlaneEmbeddingBuildBits.slot n+4 ≤ _
    unfold budget;dsimp only [m] at *;omega
  | some P =>
    let q := PlaneEmbeddingLookupBits.list P cut.val
    let rows := PlaneEmbeddingMatrixBits.assemble (rooted P) q.val
    let flips := solve (n+1) rows.val
    change f.cost+blocks'.cost+cut.cost+(n+2)*PlaneEmbeddingBuildBits.slot n+4+q.cost+rows.cost+flips.cost≤_
    have sz := PlaneEmbeddingSize.bound es v P h
    have qlim : q.cost≤1+m*(520*(n+2)^3) := by
      have k:= (PlaneEmbeddingLookupBits.lists es v P h cut.val).2
      apply k.trans;gcongr;simpa [cval] using cutlen
    have qnum : q.val.length≤m := by
      have k := (PlaneEmbeddingLookupBits.lists es v P h cut.val).1
      change (PlaneEmbeddingLookupBits.list P cut.val).val.length ≤ m
      rw [k,cval]
      exact (List.length_filterMap_le ..).trans cutlen
    have rtime : rows.cost≤(m+1)^2*(PlaneEmbeddingMatrixBits.rowBound (n+1) (n+2)+8*(n+3)) := by
      apply (PlaneEmbeddingMatrixBits.assembled (rooted P) q.val).2.trans
      unfold PlaneEmbeddingMatrixBits.rowBound PlaneEmbeddingMatrixBits.nodeCost
      gcongr
    have atime : flips.cost≤32*(n+2)^2*(m+1)^2 := by
      dsimp [flips,rows]
      rw [(PlaneEmbeddingMatrixBits.assembled ..).1]
      apply (solve_cost ..).trans;gcongr
    unfold budget;dsimp only [m] at *;omega

theorem input_bound (es : Edges (Fin n)) (v : Fin n) (cubic : ∀ u,(atVertex es u).length=3) :
    (run es v).cost≤budget (2*es.length) es.length := by
  have h := PlaneEmbeddingHandshake.input_size es cubic
  have less : n≤2*es.length := by omega
  apply (cost es v).trans
  unfold budget PlaneEmbeddingBuildBits.seedBudget PlaneEmbeddingBuildBits.stepBudget PlaneEmbeddingBuildBits.slot
    PlaneEmbeddingMatrixBits.rowBound PlaneEmbeddingMatrixBits.nodeCost
  gcongr

end MostLikelyDelaunay.PlaneEmbeddingCost
