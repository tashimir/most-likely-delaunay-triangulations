-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskTotal
import MostLikelyDelaunay.PlaneEmbeddingKeys
import MostLikelyDelaunay.GridCollarScanBits

namespace MostLikelyDelaunay.GridDiskRootBits
open BitArithmeticWords GridForest PlaneEmbeddingForest GridDiskPacked GridEdgeListProducer GridCollarScanBits

private def keep (rules : Edges (Fin n)) : List (Fin n) → Meter (List (Fin n))
  | [] => ⟨[],1⟩
  | v::vs =>
    let p := PlaneEmbeddingKeys.walk v rules
    let c := PlaneEmbeddingSpliceBits.compare p.val v
    let t := keep rules vs
    ⟨if c.val then v::t.val else t.val,p.cost+c.cost+t.cost+n+4⟩

private theorem keep_spec (rules : Edges (Fin n)) (vs : List (Fin n)) :
    (keep rules vs).val=vs.filter (fun v => decide (representative rules v=v)) ∧
    (keep rules vs).cost≤1+vs.length*((rules.length+1)*(6*n+9)+8*n+18) := by
  induction vs with
  | nil => simp [keep]
  | cons v vs ih =>
    have hp := PlaneEmbeddingKeys.walk_spec v rules
    have hc := PlaneEmbeddingSpliceBits.compare_spec (PlaneEmbeddingKeys.walk v rules).val v
    constructor
    · simp only [keep,ih.1,List.filter_cons]
      rw [hc.1,hp.1]
    · dsimp only [keep]; rw [List.length_cons,Nat.succ_mul]
      omega

def run (es : List (Port n)) : Meter (List (Fin n)) :=
  let forest := PlaneEmbeddingKeys.split es
  let r := keep forest.val.rules (List.finRange n)
  ⟨r.val,forest.cost+r.cost+(n+1)*(n+3)⟩

theorem roots_value (es : List (Port n)) :
    (run es).val=roots es ∧ (run es).cost≤100*(n+es.length+2)^3 := by
  obtain ⟨forest,size,cost⟩ := PlaneEmbeddingKeys.split_spec es
  obtain ⟨roots',bound⟩ := keep_spec (PlaneEmbeddingKeys.split es).val.rules (List.finRange n)
  constructor
  · change (keep _ _).val=_
    rw [roots',forest]; unfold roots key
    congr 1
  · simp only [List.length_finRange] at bound
    dsimp only [run]
    have r := Nat.mul_le_mul_right (6*n+9) (Nat.succ_le_succ size)
    have dimN : n+1≤n+es.length+2 := by omega
    have dimE : es.length+1≤n+es.length+2 := by omega
    have dimC : 30*n+50≤50*(n+es.length+2) := by omega
    have A := Nat.mul_le_mul (Nat.pow_le_pow_left dimE 2) dimC
    have B : (es.length+1)*(6*n+9)+8*n+18≤25*(n+es.length+2)^2 := by nlinarith
    have B' := Nat.mul_le_mul (show n≤n+es.length+2 by omega) B
    have bound' : (keep (PlaneEmbeddingKeys.split es).val.rules (List.finRange n)).cost ≤
        1+n*((es.length+1)*(6*n+9)+8*n+18) := by
      apply bound.trans
      gcongr
    nlinarith only [cost,A,bound',B',Nat.zero_le n,Nat.zero_le es.length,
      Nat.zero_le (n*es.length),Nat.zero_le (n^2),Nat.zero_le (es.length^2),
      Nat.zero_le (n^3),Nat.zero_le (es.length^3),Nat.zero_le (n^2*es.length),Nat.zero_le (n*es.length^2)]

end MostLikelyDelaunay.GridDiskRootBits
