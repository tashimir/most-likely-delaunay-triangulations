-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarOperandBits
import MostLikelyDelaunay.PlaneEmbeddingRotationBits

namespace MostLikelyDelaunay.GridRawCollarBits

open GridEdgeListProducer BitArithmeticWords GridForest PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingXor
  PlaneEmbeddingOrder PlaneEmbeddingTree PlaneEmbeddingChords PlaneEmbeddingSplice GridCollarConstructionBits
  PlaneEmbeddingProducer GridCollarScanBits BitGridInputOrbitTransfer

def run (es : Edges (Fin n)) (v : Fin n) : Meter (Option (Rotation × ℕ)) :=
  let r:=PlaneEmbeddingRotationBits.run es v
  match r.val with
  | none => ⟨none,r.cost+1⟩
  | some rs =>
    let ds:=arcRows rs
    let pre:=(4*(rs.length+ds.length)+4)*slot (capSize n)
    match ds.head? with
    | none => ⟨none,r.cost+pre⟩
    | some d =>
      let t:=material n (capSize n) rs d
      ⟨some t.val,r.cost+pre+t.cost⟩

theorem from_edges (es : Edges (Fin n)) (v : Fin n) (cubic : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup) :
    ∃ rs d,rotation es v=some rs ∧ (arcRows rs).head?=some d ∧
      (run es v).val=some ((collar n rs d).1.map (fun k => (k,(collar n rs d).2.1 k)),(collar n rs d).2.2) ∧
      (run es v).cost≤1000000000000*(es.length+1)^7 := by
  obtain ⟨P,hp,_⟩:=PlaneEmbeddingInput.from_edges es v cubic simple
  let flips:=(solve (n+1) (matrix (rooted P) (terminalPairs P es v))).val
  let rs:=output flips P
  have rot : rotation es v=some rs := by simp [rotation,hp,rs,flips,output]
  obtain ⟨d,head,met,mc⟩:=GridCollarOperandBits.first_table cubic hp flips
  have h : (PlaneEmbeddingRotationBits.run es v).val=some rs := (PlaneEmbeddingRotationBits.exact_output _ _).trans rot
  have lim := PlaneEmbeddingRotationBits.input_bound es v cubic
  have shape:=rotation_size es v rot
  have nle:=GridCollarOperandBits.vertex_count es cubic
  have mat:= (GridCollarOperandBits.edge_list_cost cubic hp flips (GridRecoveredFaceIndex.encode d)).1
  have pre : (4*(rs.length+(arcRows rs).length)+4)*slot (capSize n)≤1000000*(es.length+1)^2 := by
    have p : 4*(rs.length+(arcRows rs).length)+4≤32*es.length+4 := by omega
    have q : slot (capSize n)≤256*(8*(2*es.length+1)+1) := by unfold slot capSize;omega
    calc _ ≤ _ := Nat.mul_le_mul p q
         _ ≤ _ := by nlinarith only [Nat.zero_le es.length,Nat.zero_le (es.length^2)]
  refine ⟨rs,_,rot,head,?_,?_⟩
  · simp only [run,h,show (arcRows rs).head?=some (GridRecoveredFaceIndex.encode d) from head]
    exact congrArg some met
  · simp only [run,h,show (arcRows rs).head?=some (GridRecoveredFaceIndex.encode d) from head]
    apply (Nat.add_le_add (Nat.add_le_add lim pre) mat).trans
    unfold PlaneEmbeddingRotationBits.budget PlaneEmbeddingCost.budget PlaneEmbeddingRotationBits.unit
      PlaneEmbeddingBuildBits.seedBudget PlaneEmbeddingBuildBits.stepBudget PlaneEmbeddingBuildBits.slot
      PlaneEmbeddingMatrixBits.rowBound PlaneEmbeddingMatrixBits.nodeCost
    nlinarith only [Nat.zero_le es.length,Nat.zero_le (es.length^2),Nat.zero_le (es.length^3),
      Nat.zero_le (es.length^4),Nat.zero_le (es.length^5),Nat.zero_le (es.length^6),Nat.zero_le (es.length^7)]

end MostLikelyDelaunay.GridRawCollarBits
