-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.QueryOutput
import MostLikelyDelaunay.Original

namespace MostLikelyDelaunay.Verify
open GridEdgeListProducer GridSparseLabelBits GridSparseLabels Original
open FaceCost BitArithmeticWords DecoderProgram
open scoped DictPrimitives

def Yes (raw : List Arc) (k : ℕ) : Prop :=
  ∃ U : Finset ℕ, independent raw U ∧ k≤U.card

private def scanNames (w : ℕ) (raw : List Arc) (xs : List ℕ) :=
  all (fun v => let a:=seek w v (fields raw); ⟨a.val.2,a.cost+1⟩) xs

private def room (raw : List Arc) (k : ℕ) (xs : List ℕ) :=
  inputBits raw+width xs+k.bits.length+1

private theorem word_capacity (x : ℕ) : x<2^x.bits.length := by
  induction x using Nat.binaryRec' with
  | zero => decide
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn,List.length_cons,pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

private theorem endpoint_count (raw : List Arc) : (fields raw).length=2*raw.length := by
  simp [fields,List.length_flatMap,Nat.mul_comm]

private theorem input_length (xs : List ℕ) : xs.length≤volume xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change xs.length+1≤x.bits.length+1+volume xs
    omega

private theorem member_length {xs : List ℕ} {v : ℕ} (h : v∈xs) : v.bits.length≤volume xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    change _≤x.bits.length+1+volume xs
    obtain e|mem:=List.mem_cons.mp h
    · subst v;omega
    · exact (ih mem).trans (Nat.le_add_left ..)

private theorem in_names (v : ℕ) (raw : List Arc) : v∈fields raw ↔ v∈names raw := by
  simp [fields,names]

private theorem names_check (w : ℕ) (raw : List Arc) (xs : List ℕ)
    (hf : (fields raw).length≤w) (hl : xs.length≤w) (hw : ∀ v∈xs,v.bits.length≤w) :
    ((scanNames w raw xs).val=true ↔ ∀ v∈xs,v∈names raw) ∧
    (scanNames w raw xs).cost≤1+w*(w*(4*w+8)+3) := by
  let f (v : ℕ) : Meter Bool := let a:=seek w v (fields raw);⟨a.val.2,a.cost+1⟩
  have eq (v) (mem:v∈xs) : (f v).val=decide (v∈fields raw) := congrArg Prod.snd (seek_spec w v (hw _ mem) _).1
  have bd (v) (mem:v∈xs) : (f v).cost≤w*(4*w+8)+2 := by
    have time:=(seek_spec w v (hw _ mem) (fields raw)).2
    have inc:=Nat.mul_le_mul_right (4*w+8) hf
    change (seek w v (fields raw)).cost+1≤_
    omega
  obtain ⟨values,cost⟩:=all_spec f xs _ bd
  change ((all f xs).val=true ↔ _) ∧ _
  rw [values,List.all_eq_true]
  refine ⟨⟨fun yes v mem=>(in_names v raw).1 (of_decide_eq_true ((eq v mem).symm.trans (yes v mem))),
    fun yes v mem=>(eq v mem).trans (decide_eq_true ((in_names v raw).2 (yes v mem)))⟩,?_⟩
  exact cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1)

private theorem edge_check (w : ℕ) (raw : List Arc) (xs : List ℕ) (hr : raw.length≤w)
    (hx : xs.length≤w) (he : ∀ e∈raw,e.1.bits.length≤w ∧ e.2.bits.length≤w) :
    ((edges w xs raw).val=true ↔ ∀ e∈raw, ¬(e.1∈xs ∧ e.2∈xs)) ∧
    (edges w xs raw).cost≤1+w*(2*(w*(4*w+8))+5) := by
  let f (e : Arc) : Meter Bool :=
    let a:=seek w e.1 xs
    let b:=seek w e.2 xs
    ⟨!(a.val.2 && b.val.2),a.cost+b.cost+2⟩
  have eq e (mem:e∈raw) : ((f e).val=true ↔ ¬(e.1∈xs ∧ e.2∈xs)) := by
    dsimp only [f]
    rw [(seek_spec w e.1 (he _ mem).1 xs).1,(seek_spec w e.2 (he _ mem).2 xs).1]
    by_cases hit : e.1∈xs <;> simp [hit]
  have bd e (mem:e∈raw) : (f e).cost≤2*(w*(4*w+8))+4 := by
    have a:=(seek_spec w e.1 (he _ mem).1 xs).2
    have b:=(seek_spec w e.2 (he _ mem).2 xs).2
    have h:=Nat.mul_le_mul_right (4*w+8) hx
    dsimp only [f];omega
  obtain ⟨values,cost⟩:=all_spec f raw _ bd
  change ((all f raw).val=true ↔ _) ∧ _
  rw [values,List.all_eq_true]
  exact ⟨⟨fun ok e he=>(eq e he).1 (ok e he),fun ok e he=>(eq e he).2 (ok e he)⟩,
    cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) 1)⟩

def check (raw : List Arc) (k : ℕ) (xs : List ℕ) : Meter Bool :=
  let w:=room raw k xs
  let d:=dictionary w xs
  let namesOk:=scanNames w raw xs
  let edgesOk:=edges w xs raw
  let enough:=ripple true w d.val.length k 1
  ⟨namesOk.val && edgesOk.val && (enough.val.2==1),
    d.cost+namesOk.cost+edgesOk.cost+enough.cost+8*(w+1)^2⟩

private theorem check_spec (raw : List Arc) (k : ℕ) (xs : List ℕ) :
    ((check raw k xs).val=true ↔ independent raw xs.toFinset ∧ k≤xs.toFinset.card) ∧
    (check raw k xs).cost≤100*(room raw k xs+1)^4 := by
  let w:=room raw k xs
  have wit : w=inputBits raw+width xs+k.bits.length+1:=rfl
  have hl : xs.length≤w := by have:=length_le_width xs;omega
  have hw (v) (mem:v∈xs) : v.bits.length≤w := by
    have le : v.bits.length≤width xs:=width_le_of_mem mem
    omega
  have field_len : (fields raw).length≤w := by
    have n:=input_length (fields raw)
    change w=volume (fields raw)+1+width xs+k.bits.length+1 at wit
    omega
  have hr : raw.length≤w := by have:=endpoint_count raw;omega
  have hf (e) (mem:e∈raw) : e.1.bits.length≤w ∧ e.2.bits.length≤w := by
    have a : e.1∈fields raw := List.mem_flatMap.mpr ⟨e,mem,by simp⟩
    have b : e.2∈fields raw := List.mem_flatMap.mpr ⟨e,mem,by simp⟩
    have A:=member_length a
    have B:=member_length b
    change w=volume (fields raw)+1+width xs+k.bits.length+1 at wit
    omega
  obtain ⟨nd,nc⟩:=names_check w raw xs field_len hl hw
  obtain ⟨ed,ec⟩:=edge_check w raw xs hr hl hf
  obtain ⟨d,dc⟩:=dictionary_spec w xs hl hw
  have dd:=dc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)
  have card : (dictionary w xs).val.length=xs.toFinset.card := by
    rw [d,←List.toFinset_card_of_nodup (List.nodup_dedup _)]
    simp
  have kfit := (word_capacity k).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show k.bits.length≤w by omega))
  have lfit : (dictionary w xs).val.length<2^w := by
    rw [d];exact ((List.dedup_sublist (l:=xs)).length_le.trans hl).trans_lt (Nat.lt_two_pow_self (n:=w))
  have carry:=(compare_sub w (dictionary w xs).val.length k lfit kfit).1
  refine ⟨?_,?_⟩
  · change ((scanNames w raw xs).val && (edges w xs raw).val && ((ripple true w (dictionary w xs).val.length k 1).val.2==1))=true ↔ _
    rw [card] at carry ⊢
    simp only [Bool.and_eq_true,beq_iff_eq,nd,ed,carry,independent,List.mem_toFinset]
  · change (dictionary w xs).cost+(scanNames w raw xs).cost+(edges w xs raw).cost+
      (ripple true w (dictionary w xs).val.length k 1).cost+8*(w+1)^2 ≤ 100*(w+1)^4
    rw [ripple_cost]
    nlinarith only [dd,nc,ec,Nat.zero_le (w^4),Nat.zero_le (w^3),Nat.zero_le (w^2),Nat.zero_le w]

theorem check_iff (raw : List Arc) (k : ℕ) (xs : List ℕ) :
    (check raw k xs).val=true ↔ independent raw xs.toFinset ∧ k≤xs.toFinset.card :=
  (check_spec ..).1

theorem sound (raw : List Arc) (k : ℕ) (xs : List ℕ) :
    (check raw k xs).val=true → Yes raw k := fun h=>⟨xs.toFinset,(check_iff ..).1 h⟩

theorem complete (raw : List Arc) (k : ℕ) (xs : List ℕ) :
    maximum raw xs.toFinset → Yes raw k → (check raw k xs).val=true := by
  rintro best ⟨U,ind,card⟩
  exact (check_iff ..).2 ⟨best.1,card.trans (best.2 U ind)⟩

theorem cost (raw : List Arc) (k : ℕ) (xs : List ℕ) :
    (check raw k xs).cost ≤ 100*(inputBits raw+width xs+k.bits.length+2)^4 := (check_spec ..).2

end MostLikelyDelaunay.Verify
