-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.DictTapeCount
import MostLikelyDelaunay.DecoderEncoding
import Mathlib.Data.Nat.Choose.Bounds

namespace MostLikelyDelaunay.DictTape
open BitArithmeticWords DecoderBits DecoderProgram DecoderTape
open DecoderOracle DecoderFaces Reduction MeasureTheory DictPrimitives
open scoped DictPrimitives

abbrev run := DictTapeCount.run
theorem evaluated (fs : List Face) (es : List (ℕ×ℕ)) (bs : List Block) :
    (run fs es bs).val=DecoderTape.width fs es bs :=
  DictTapeCount.evaluated fs es bs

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

private theorem face_width (n : ℕ) (fs : List Face) (fit : ∀ f∈fs,∀ x∈labels f,x≤n) :
    table tri fs≤1+fs.length*(3*n+5) := by
  induction fs with
  | nil => change 1 ≤ 1 + 0 * (3*n+5); omega
  | cons f fs ih =>
    have term (x) (hx : x∈labels f) := (bits_bound x).trans (fit f List.mem_cons_self x hx)
    have a:=term f.1 (by simp [labels]);have b:=term f.2.1 (by simp [labels]);have c:=term f.2.2 (by simp [labels])
    have tail:=ih (fun g hg=>fit g (.tail _ hg))
    change f.1.bits.length+1+(f.2.1.bits.length+1+(f.2.2.bits.length+1+1))+1+table tri fs≤1+(fs.length+1)*(3*n+5)
    rw [Nat.add_mul,Nat.one_mul];omega

private theorem label_range {n : ℕ} {T : Faces n} {fs : List Face}
    (enc : faceSet fs=T.map (carry (number n))) (f : Face) (hin : f∈fs) (x : ℕ) (hx : x∈labels f) : x≤n := by
  have mem : DecoderBits.set f∈faceSet fs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,hin,rfl⟩)
  rw [enc] at mem
  obtain ⟨F,_,eq⟩:=Finset.mem_map.mp mem
  have contains : x∈(carry (number n)) F:=eq ▸ List.mem_toFinset.mpr hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp contains
  exact i.isLt.le

theorem modal_polynomial : ∃ C k : ℕ,∀ (n : ℕ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (y : Fin n→GridCurves.Point)
    (T : Faces n),Modal ν y T → ∀ fs : List Face,faceSet fs=T.map (carry (number n)) →
    (fs.map DecoderBits.set).Nodup → ∀ (raw : List GridEdgeListProducer.Arc) (bs : List Block),
    (run fs raw bs).cost ≤ C*(n+GridSparseLabelBits.inputBits raw+FaceCost.width bs+1)^k := by
  let w : FaceCost.P := .plus (.k 2) (.plus (.times (FaceCost.powP .var 3) (.plus (.times (.k 3) .var) (.k 5))) (.times (.k 2) .var))
  let p : FaceCost.P := .times (.k 200) (FaceCost.powP (.plus w (.k 1)) 2)
  obtain ⟨C,k,budget⟩:=p.power
  refine ⟨C,k,?_⟩
  intro n ν _ y T modal fs enc nd raw bs
  let L:=n+GridSparseLabelBits.inputBits raw+FaceCost.width bs
  have N : n≤L := by dsimp [L];omega
  obtain ⟨_,_,size,small,_⟩:=DecoderEncoding.modal_encoding ν y modal
  have num : (faceSet fs).card=fs.length := by simpa only [faceSet,List.length_map] using List.toFinset_card_of_nodup nd
  rw [enc,Finset.card_map] at num
  have len : fs.length≤L^3 := by
    rw [←num,←size];exact small.trans ((Nat.choose_le_pow n 3).trans (Nat.pow_le_pow_left N 3))
  have a:=(face_width n fs (label_range enc)).trans (Nat.add_le_add_left (Nat.mul_le_mul len (by omega : 3*n+5≤3*L+5)) 1)
  have b:=sparse raw
  have c:=twice block_b bs
  have total : DecoderTape.width fs raw bs ≤ w.atN L := by
    change table tri fs+table arc raw+table block bs+1 ≤ _
    simp only [w,FaceCost.P.atN,FaceCost.powP_at]
    dsimp only [L] at *;omega
  apply (DictTapeCount.run_bound fs raw bs).trans
  exact (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (Nat.add_le_add_right total 1) 2)).trans (by
    simpa only [p,FaceCost.P.atN,FaceCost.powP_at,L] using budget L)

end MostLikelyDelaunay.DictTape
