-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridPeelRunBits
import MostLikelyDelaunay.GridRawCollarBits
import MostLikelyDelaunay.GridRecoveredInputDisk

namespace MostLikelyDelaunay.GridRecoveredPeelBits
open BitArithmeticWords GridPeelListBits GridInsertion GridDiskPeel GridContourPeeling GridEdgeListProducer
  GridCollarRowBits GridCollarConstructionBits GridCollarScanBits GridCollarOperandBits
  GridForest PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingXor PlaneEmbeddingProducer
  PlaneEmbeddingRotationRows BitGridInputEmbedding

def steps (n : ℕ) (rs : Rotation) (seed : Arc) (active : List ℕ) (tip : ℕ) : Meter (Option (List (Step ℕ))) :=
  let ds:=arcRows rs
  let row:=readRow n (capSize n) rs ds seed
  let raw:=peeled seed.1 seed.2 row active.length active [seed.1,tip,seed.2]
  let prep:=(4*(rs.length+ds.length)+4)*slot (capSize n)+(active.length+1)*(capSize n+2)
  match raw.val with
  | none => ⟨none,raw.cost+prep+1⟩
  | some rev => ⟨some rev.reverse,raw.cost+prep+rev.length*(3*capSize n+8)+2⟩

theorem size_of_order {a b : ℕ} {seen outer edges steps}
    (s : BitGridInputRestore.Shelling a b seen outer edges steps) : steps.length+2=seen.length := by
  induction s with
  | base => rfl
  | reinsert _ _ _ ih => simp at *; omega

def budget (m : ℕ) := 100000000000000*(m+1)^5

theorem from_edges {n : ℕ} (es : Edges (Fin n)) (v : Fin n) (deg : ∀ u,(atVertex es u).length=3)
    (simplicity : (darts es).Nodup) (pl : Spherical es v) {rs : Rotation} (hr : GridEdgeListProducer.rotation es v=some rs)
    {s : Arc} (hs : (arcRows rs).head?=some s) :
    let c:=collar n rs s
    ∃ out : Certified s.1 s.2 [s.1,c.2.2,s.2],
      peel s.1 s.2 c.2.1 c.1.length c.1 [s.1,c.2.2,s.2]=some out ∧
      (steps n rs s c.1 c.2.2).val=some out.steps ∧ (steps n rs s c.1 c.2.2).cost≤budget es.length := by
  dsimp only
  obtain ⟨rr,ok,t,first,K,D,_⟩:=GridRecoveredInputDisk.input_disk_original es v deg simplicity pl
  obtain rfl : rr=rs := Option.some.inj (ok.symm.trans hr)
  obtain rfl : t=s := Option.some.inj (first.symm.trans hs)
  obtain ⟨P,x,_,hp,hrows,_,_⟩:=GridRecoveredMap.recovered_map es v deg simplicity pl
  obtain rfl : rr=output x P := Option.some.inj (hr.symm.trans hrows)
  let rs:=output x P
  let c:=collar n rs t
  let H:=capSize n
  let X:=capSize (2*es.length)
  let C:=100000000*(es.length+1)^3
  let row:=readRow n H rs (arcRows rs) t
  have sizes:=physical_bounds deg hp x t
  have exactRow (u : ℕ) : (row u).val=c.2.1 u := (read_spec n H H rs t u sizes.1 sizes.2.1).1
  have rowEq : (fun u => (row u).val)=c.2.1 := funext exactRow
  have Hle : H≤X := by dsimp [H,X,capSize]; have := vertex_count es deg; omega
  obtain ⟨la,full⟩:=working_set deg simplicity hp x t
  have fa : Fits X c.1 := fun u hu => ((full _ hu).1).trans Hle
  have bc (u : ℕ) (mem : u∈[t.1,c.2.2,t.2]) := fa u (D.included u mem)
  have bounded (u : ℕ) (hu : u∈c.1) : Fits X (row u).val ∧ (row u).val.length≤X ∧ (row u).cost≤C := by
    rw [exactRow]
    exact ⟨fun w hw => fa _ ((full _ hu).2.2 _ hw),((full _ hu).2.1).trans Hle,(edge_list_cost deg hp x t).2 u⟩
  obtain ⟨out,found,labels,_⟩:=D.peels
  have run:=run_spec row (rowEq.symm ▸ D) c.1.length X X C (bc _ (by simp)) (bc _ (by simp)) fa (la.trans Hle) bounded
  rw [rowEq] at run
  have pattern:=GridPeelTape.projects t.1 t.2 c.2.1 c.1.length c.1 [t.1,c.2.2,t.2] found
  have val : (peeled t.1 t.2 row c.1.length c.1 [t.1,c.2.2,t.2]).val=some out.steps.reverse :=
    run.1.trans pattern
  have A : c.1.length≤X := la.trans Hle
  have S : out.steps.length≤X := by have sz:=size_of_order out.sound; rw [labels.length_eq] at sz; omega
  have R : rs.length≤X := sizes.1.1.trans Hle
  have T : (arcRows rs).length≤X := sizes.2.1.trans Hle
  dsimp only [row,H] at val
  refine ⟨out,found,?_,?_⟩
  · change (steps n rs t c.1 c.2.2).val=_
    simp only [steps,val,List.reverse_reverse]
  · change (steps n rs t c.1 c.2.2).cost≤_
    simp only [steps,val,List.length_reverse]
    have prep:=Nat.mul_le_mul (show 4*(rs.length+(arcRows rs).length)+4≤4*(X+X)+4 by omega)
      (show slot H≤slot X by dsimp [slot]; omega)
    have count:=Nat.mul_le_mul (Nat.succ_le_succ A) (show H+2≤X+2 by omega)
    have ret:=Nat.mul_le_mul S (show 3*H+8≤3*X+8 by omega)
    have loop:=(run.2).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ A))
    change _ + ((4*(rs.length+(arcRows rs).length)+4)*slot H+(c.1.length+1)*(H+2))+
      out.steps.length*(3*H+8)+2≤budget es.length
    calc _ ≤ (X+1)*layer X X C+((4*(X+X)+4)*slot X+(X+1)*(X+2))+X*(3*X+8)+2 :=
           Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add loop (Nat.add_le_add prep count)) ret) 2
         _ ≤ _ := by
           dsimp only [X,C,capSize,layer,scanBudget,score,slot,budget]
           nlinarith only [Nat.zero_le es.length,Nat.zero_le (es.length^2),Nat.zero_le (es.length^3),
             Nat.zero_le (es.length^4),Nat.zero_le (es.length^5)]
end MostLikelyDelaunay.GridRecoveredPeelBits
