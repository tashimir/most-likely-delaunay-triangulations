-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.OraclePrograms
import MostLikelyDelaunay.QueryOutput

namespace MostLikelyDelaunay.MachineTime
open BitArithmeticWords DecoderBits DecoderProgram DecoderTape
open DecoderOracle DecoderFaces Reduction MeasureTheory DictPrimitives
open scoped DictPrimitives

private theorem twice [FaceCost.Width α] {f : α→ℕ} (h : ∀ x,f x≤2*FaceCost.width x) (xs : List α) :
    table f xs≤2*FaceCost.width xs := by
  induction xs with
  | nil => change 1 ≤ 2 * 1; decide
  | cons x xs ih =>
    have:=h x
    change f x+1+table f xs≤2*(FaceCost.width x+1+FaceCost.width xs)
    omega

private theorem quartet (q : Quartet) : quad q≤2*FaceCost.width q := by
  have eq : List.ofFn q=[q 0,q 1,q 2,q 3] := by simp [List.ofFn_succ]
  rw [quad,eq]
  change (q 0).bits.length+1+((q 1).bits.length+1+((q 2).bits.length+1+((q 3).bits.length+1+1)))≤
    2*((q 0).bits.length+(q 1).bits.length+(q 2).bits.length+(q 3).bits.length+4)
  omega

private theorem row_b (r : Row) : row r≤2*FaceCost.width r := by
  have a:=quartet r.marked
  have b:=twice quartet r.cycle
  change r.name.bits.length+quad r.marked+table quad r.cycle+1 ≤
    2*(r.name.bits.length+(FaceCost.width r.marked+FaceCost.width r.cycle+1)+1)
  omega

private theorem block_b (b : Block) : block b≤2*FaceCost.width b := by
  have a:=twice row_b b.rows
  have c:=twice quartet b.bridges
  change table row b.rows+table quad b.bridges+1≤2*(FaceCost.width b.rows+FaceCost.width b.bridges+1)
  omega

private theorem sparse (es : List (ℕ×ℕ)) : table arc es≤2*GridSparseLabelBits.inputBits es := by
  induction es with
  | nil => decide
  | cons e es ih =>
    have localSize : GridSparseLabelBits.inputBits (e::es)=e.1.bits.length+e.2.bits.length+2+
      GridSparseLabelBits.inputBits es := by
      simp [GridSparseLabelBits.inputBits,GridSparseLabelBits.volume,GridSparseLabelBits.fields,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      omega
    rw [localSize]
    change e.1.bits.length+e.2.bits.length+2+1+table arc es≤_
    omega

private theorem face_width (f : Face) : tri f≤2*FaceCost.width f := by
  change f.1.bits.length+1+(f.2.1.bits.length+1+(f.2.2.bits.length+1+1))≤
    2*(f.1.bits.length+(f.2.1.bits.length+f.2.2.bits.length+1)+1)
  omega

theorem tape_width (fs : List Face) (raw : List GridEdgeListProducer.Arc) (bs : List Block) :
    DecoderTape.width fs raw bs≤2*(FaceCost.width fs+GridSparseLabelBits.inputBits raw+FaceCost.width bs)+1 := by
  have a:=twice face_width fs
  have b:=sparse raw
  have c:=twice block_b bs
  change table tri fs+table arc raw+table block bs+1≤_
  omega

theorem polynomial : ∃ C d : ℕ,∀ (fs : List Face) (raw : List GridEdgeListProducer.Arc) (bs : List Block),
    FaceCost.width (OraclePrograms.resume raw bs fs).val+(OraclePrograms.resume raw bs fs).cost≤
      C*(FaceCost.width fs+GridSparseLabelBits.inputBits raw+FaceCost.width bs+1)^d := by
  let W : FaceCost.P := .plus (.times (.k 2) .var) (.k 2)
  let P : FaceCost.P := .plus (.times (.k 200) (FaceCost.powP W 2))
    (.plus (.times (.k 10000) (FaceCost.powP W 4)) (.plus (.times (.k 2) .var) (.k 3)))
  obtain ⟨C,d,eval⟩:=P.power
  refine ⟨C,d,fun fs raw bs=>?_⟩
  let L:=FaceCost.width fs+GridSparseLabelBits.inputBits raw+FaceCost.width bs
  let w:=DecoderTape.width fs raw bs
  have scan : w+1≤2*L+2:=Nat.add_le_add_right (tape_width fs raw bs) 1
  have read := (DictTapeCount.run_bound fs raw bs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scan 2))
  have decode := (DecoderTape.polynomial fs raw bs).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scan 4))
  have out := QueryOutput.written w fs raw bs
  have dict : FaceCost.width bs≤L := by dsimp [L];omega
  apply Nat.le_trans _ (eval L)
  dsimp only [OraclePrograms.resume]
  rw [DictTape.evaluated]
  change FaceCost.width (run w fs raw bs).val+((DictTapeCount.run fs raw bs).cost+
    (run w fs raw bs).cost+FaceCost.width (run w fs raw bs).val+1)≤_
  change (run w fs raw bs).cost≤_ at decode
  simp only [P,W,FaceCost.P.atN,FaceCost.powP_at]
  omega

end MostLikelyDelaunay.MachineTime
