-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.DecoderEncoding
import MostLikelyDelaunay.CapSize
import Mathlib.Data.Nat.Choose.Bounds

namespace MostLikelyDelaunay.DecoderWidth
open DecoderBits DecoderProgram DecoderRepresentation DecoderOracle
open CandidateTemplate GridSparseLabels GridEdgeListProducer Probability GridSparseLabelBits
open DecoderTape

private theorem upper (f : α→ℕ) (xs : List α) (c : ℕ) (fit : ∀ a∈xs,f a≤c) :
    DecoderTape.table f xs≤1+xs.length*(c+1) := by
  induction xs with
  | nil => simp [DecoderTape.table]
  | cons a xs ih =>
    have head:=fit a List.mem_cons_self
    have tail:=ih (fun b h=>fit b (.tail _ h))
    simp only [DecoderTape.table,List.length_cons,Nat.add_mul,Nat.one_mul];omega

private theorem bits_le (x : ℕ) : x.bits.length≤x := by
  induction x using Nat.binaryRec' with
  | zero => rfl
  | bit b x valid ih =>
    rw [Nat.bits_append_bit x b valid,List.length_cons,Nat.bit_val]
    cases b <;> simp_all <;> omega

private theorem inRaw {x : ℕ} {xs : List ℕ} (h : x∈xs) : x.bits.length≤volume xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    change x.bits.length≤y.bits.length+1+volume ys
    rcases List.mem_cons.mp h with rfl|mem
    · omega
    · have:=ih mem;omega

private theorem inName {raw : List Arc} {x : ℕ} (h : x∈names raw) : x.bits.length ≤ inputBits raw :=
  (inRaw (xs:=fields raw) (List.mem_dedup.mp h)).trans (Nat.le_add_right _ _)

def qmax (k : ℕ) := 1+4*(k+1)
def rowMax (k : ℕ) := k+qmax k+(1+k*(qmax k+1))+1
def blockMax (k : ℕ) := (1+k*(rowMax k+1))+(1+k*(qmax k+1))+1

variable {raw : List Arc} (A : Template raw)
attribute [local irreducible] Enumerated.sites Enumerated.table GridSparseLabels.names
  Probability.rows SingleConcreteChart.vertex

private theorem qsmall {cap k : ℕ} (site : (Enumerated.sites raw cap).length≤k)
    (b : CandidateTemplate.Block cap) (q : Cells A.D) : quad (numeric A b q)≤qmax k := by
  apply (upper _ _ k ?_).trans_eq
  · simp [qmax]
  · intro z h
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
    exact (bits_le _).trans ((SingleConcreteChart.vertex A b q i).isLt.le.trans site)

private theorem rsmall {cap k : ℕ} (site : (Enumerated.sites raw cap).length≤k) (rawsize : inputBits raw≤k)
    (cells : SingleSchedule.count A cap≤k) (b : CandidateTemplate.Block cap) (i : Original.Vertex raw) :
    row (rowOf raw A.D A.contacts (numeric A b) i)≤rowMax k := by
  let inc (j : Id A.D i) : Σ _ : CandidateTemplate.Block cap,Cells A.D := ⟨b,.inl ⟨i,j⟩⟩
  have ccard : Fintype.card (Id A.D i)≤SingleSchedule.count A cap :=
    Fintype.card_le_of_injective inc (by intro j h eq;simpa [inc] using eq)
  have lens : (Probability.rows A.D i).length≤k := by
    simpa only [Probability.Id,Fintype.card_fin] using ccard.trans cells
  have nam := (inName (raw:=raw) ((names raw).get_mem i)).trans rawsize
  have cycle := upper quad ((rowOf raw A.D A.contacts (numeric A b) i).cycle) (qmax k) (by
    intro a h
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
    exact qsmall A site b _)
  have cl : (rowOf raw A.D A.contacts (numeric A b) i).cycle.length=(Probability.rows A.D i).length := by simp [rowOf]
  rw [cl] at cycle
  have tail:=cycle.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ lens) 1)
  change (Original.label raw i).bits.length + quad (numeric A b (.inl ⟨i,marked A.D A.contacts i⟩)) +
    DecoderTape.table quad _+1≤_
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add nam (qsmall A site b _)) tail) 1

private theorem bsmall {cap k : ℕ} (site : (Enumerated.sites raw cap).length≤k) (rawsize : inputBits raw≤k)
    (cells : SingleSchedule.count A cap≤k) (verts : (names raw).length≤k) (b : CandidateTemplate.Block cap) :
    block (blockOf raw A.D A.contacts (numeric A b))≤blockMax k := by
  let z:=blockOf raw A.D A.contacts (numeric A b)
  have ls : z.rows.length≤k := by simpa [z,blockOf] using verts
  have es : z.bridges.length≤k := by
    simp only [z,blockOf,List.length_map,List.length_finRange,(GridSparsePipeline.input_fits raw).2.2]
    exact (GridSparsePipeline.input_fits raw).1.trans rawsize
  have a:=upper row z.rows (rowMax k) (by
    intro r h;obtain ⟨i,_,rfl⟩:=List.mem_map.mp h;exact rsmall A site rawsize cells b i)
  have c:=upper quad z.bridges (qmax k) (by
    intro q h;obtain ⟨e,_,rfl⟩:=List.mem_map.mp h;exact qsmall A site b _)
  exact Nat.add_le_add_right (Nat.add_le_add
    (a.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ls) 1))
    (c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ es) 1))) 1

theorem width_bound {cap k : ℕ} (site : (Enumerated.sites raw cap).length≤k) (rawsize : inputBits raw≤k)
    (cells : SingleSchedule.count A cap≤k) (verts : (names raw).length≤k)
    (order : List (CandidateTemplate.Block cap)) (blocks : order.length≤k)
    (fs : List Face) (amount : fs.length≤k^3) (fit : ∀ f∈fs,∀ x∈labels f,x<=(Enumerated.sites raw cap).length) :
    width fs raw (dictionary A order)≤500*(k+1)^5 := by
  have faces:=upper tri fs (1+3*(k+1)) (by
    intro f h;exact upper _ _ k (fun x mem=>(bits_le x).trans ((fit _ h _ mem).trans site)))
  have al := (GridSparsePipeline.input_fits raw).1.trans rawsize
  have arcs:=upper arc raw (2*k+2) (by
    intro e h
    have look (x : ℕ) (hx : x∈[e.1,e.2]) : x.bits.length≤k :=
      ((inRaw (xs:=fields raw) (List.mem_flatMap.mpr ⟨e,h,hx⟩)).trans (Nat.le_add_right _ 1)).trans rawsize
    have a:=look e.1 (by simp);have b:=look e.2 (by simp);dsimp only [arc];omega)
  have dict:=upper block (dictionary A order) (blockMax k) (by
    intro z h;obtain ⟨b,_,rfl⟩:=List.mem_map.mp h;exact bsmall A site rawsize cells verts b)
  have dl : (dictionary A order).length=order.length := by simp [DecoderOracle.dictionary]
  rw [dl] at dict
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (faces.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ amount) 1))
    (arcs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ al) 1)))
    (dict.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ blocks) 1))) 1).trans
  unfold blockMax rowMax qmax;ring_nf;omega

end MostLikelyDelaunay.DecoderWidth
