-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.GridSparseInputTransfer
import MostLikelyDelaunay.GridForestBits
import Mathlib.Data.Nat.Bits

namespace MostLikelyDelaunay.GridSparseLabelBits
open BitArithmeticWords GridEdgeListProducer GridSparseLabels

def fields (raw : List Arc) := raw.flatMap (fun p => [p.1,p.2])
def volume (xs : List ℕ) := (xs.map (fun x => x.bits.length+1)).sum
def inputBits (raw : List Arc) := volume (fields raw)+1

private theorem length_volume (xs : List ℕ) : xs.length≤volume xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change xs.length+1≤x.bits.length+1+volume xs
    omega

private theorem size_volume {x : ℕ} {xs : List ℕ} (h : x∈xs) : x.bits.length≤volume xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    change x.bits.length≤y.bits.length+1+volume ys
    rcases List.mem_cons.mp h with rfl|mem
    · omega
    · exact (ih mem).trans (Nat.le_add_left ..)

private theorem read_word (n : ℕ) : n.bits.foldr Nat.bit 0=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n pos ih => simp [Nat.bits_append_bit n b pos,ih]

private theorem equal_word (x y : ℕ) : x.bits=y.bits ↔ x=y := by
  constructor
  · intro eq
    simpa only [read_word] using congrArg (List.foldr Nat.bit 0) eq
  · exact fun eq => eq ▸ rfl

def seek (w x : ℕ) : List ℕ → Meter (ℕ × Bool)
  | [] => ⟨(0,false),1⟩
  | y::ys =>
    let t := GridForestBits.compare x.bits y.bits
    if t.val then ⟨(0,true),t.cost+w+3⟩ else
      let r := seek w x ys
      ⟨(r.val.1+1,r.val.2),r.cost+t.cost+w+3⟩

theorem seek_spec (w x : ℕ) (hx : x.bits.length≤w) (ys : List ℕ) :
    (seek w x ys).val=(ys.idxOf x,decide (x∈ys)) ∧
    (seek w x ys).cost≤ys.length*(4*w+8)+1 := by
  induction ys with
  | nil => simp [seek]
  | cons y ys ih =>
    obtain ⟨value,time⟩ := GridForestBits.compare_correct x.bits y.bits
    by_cases h : x=y
    · subst y
      have eq : (GridForestBits.compare x.bits x.bits).val=true := by simp [value]
      simp only [seek,eq,ite_true,List.idxOf_cons_self,List.mem_cons_self,decide_true, true_and,List.length_cons]
      rw [Nat.add_mul,one_mul]
      omega
    · have neq : (GridForestBits.compare x.bits y.bits).val=false := by
        rw [value]; exact decide_eq_false (fun e => h ((equal_word _ _).1 e))
      simp only [seek,neq,Bool.false_eq_true,ite_false,ih.1,List.idxOf_cons_ne _ (Ne.symm h),List.mem_cons,
        h,false_or,List.length_cons,true_and]
      rw [Nat.add_mul,one_mul]
      omega

def dictionary (w : ℕ) : List ℕ → Meter (List ℕ)
  | [] => ⟨[],1⟩
  | x::xs =>
    let d := dictionary w xs
    let test := seek w x d.val
    ⟨if test.val.2 then d.val else x::d.val,d.cost+test.cost+w+3⟩

theorem dictionary_spec (w : ℕ) (xs : List ℕ) (cap : xs.length≤w) (fit : ∀ x∈xs,x.bits.length≤w) :
    (dictionary w xs).val=xs.dedup ∧
    (dictionary w xs).cost≤xs.length*((w+1)*(5*w+12))+1 := by
  induction xs with
  | nil => simp [dictionary]
  | cons x xs ih =>
    have n := List.length_cons (a:=x) (as:=xs)
    obtain ⟨same,run⟩ := ih (by omega) (fun z h => fit z (.tail _ h))
    have ⟨lookup,work⟩ := seek_spec w x (fit x List.mem_cons_self) xs.dedup
    have len : xs.dedup.length≤w := (List.dedup_sublist (l:=xs)).length_le.trans (by omega)
    constructor
    · change (if (seek w x (dictionary w xs).val).val.2 then _ else _)=(x::xs).dedup
      rw [same,lookup]
      by_cases mem : x∈xs
      · simp [mem,List.dedup_cons_of_mem mem]
      · simp [mem,List.dedup_cons_of_notMem mem]
    · change (dictionary w xs).cost+(seek w x (dictionary w xs).val).cost+w+3≤_
      rw [same,List.length_cons,Nat.add_mul,one_mul]
      have bound := work.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (4*w+8) len) 1)
      nlinarith

def numberEdges (w : ℕ) (ds : List ℕ) : List Arc → Meter (List Arc)
  | [] => ⟨[],1⟩
  | p::ps =>
    let a := seek w p.1 ds
    let b := seek w p.2 ds
    let rest := numberEdges w ds ps
    ⟨(a.val.1,b.val.1)::rest.val,a.cost+b.cost+rest.cost+2*w+3⟩

theorem number_spec (w : ℕ) (ds : List ℕ) (raw : List Arc) (cap : ds.length≤w)
    (fit : ∀ e∈raw,e.1.bits.length≤w ∧ e.2.bits.length≤w) :
    (numberEdges w ds raw).val=raw.map (fun p => (ds.idxOf p.1,ds.idxOf p.2)) ∧
    (numberEdges w ds raw).cost≤raw.length*((w+1)*(10*w+24))+1 := by
  induction raw with
  | nil => simp [numberEdges]
  | cons p ps ih =>
    have ⟨pa,pb⟩ := fit p List.mem_cons_self
    obtain ⟨av,ac⟩ := seek_spec w _ pa ds
    obtain ⟨bv,bc⟩ := seek_spec w _ pb ds
    obtain ⟨rv,rc⟩ := ih (fun e h => fit e (.tail _ h))
    simp only [numberEdges,av,bv,rv,List.map_cons,List.length_cons,true_and]
    have first := ac.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (4*w+8) cap) 1)
    have second := bc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (4*w+8) cap) 1)
    rw [Nat.add_mul,one_mul]
    nlinarith

def compress (raw : List Arc) : Meter (List ℕ × List Arc) :=
  let w := inputBits raw
  let d := dictionary w (fields raw)
  let es := numberEdges w d.val raw
  ⟨(d.val,es.val),d.cost+es.cost+4*w+5⟩

theorem compressed (raw : List Arc) :
    (compress raw).val=(names raw,rawLabels (encoded raw)) ∧
    (compress raw).cost≤50*(inputBits raw+1)^3 := by
  let w := inputBits raw
  have cap : (fields raw).length≤w := (length_volume _).trans (Nat.le_succ _)
  have fit : ∀ x∈fields raw,x.bits.length≤w := fun x hx => (size_volume hx).trans (Nat.le_succ _)
  have shape : (fields raw).length=2*raw.length := by simp [fields,List.length_flatMap,Nat.mul_comm]
  have n := (compact raw).2.trans (shape ▸ cap)
  obtain ⟨dv,dc⟩ := dictionary_spec w (fields raw) cap fit
  change (dictionary w (fields raw)).val=names raw at dv
  have two (p : Arc) (h : p∈raw) : p.1.bits.length≤w ∧ p.2.bits.length≤w := by
    exact ⟨fit _ (List.mem_flatMap.mpr ⟨p,h,by simp⟩),fit _ (List.mem_flatMap.mpr ⟨p,h,by simp⟩)⟩
  obtain ⟨ev,ec⟩ := number_spec w (names raw) raw n two
  have indices : (rawLabels (encoded raw))=raw.map (fun p => ((names raw).idxOf p.1,(names raw).idxOf p.2)) := by
    let f (p : Arc) := ((names raw).idxOf p.1,(names raw).idxOf p.2)
    change (raw.attach.map (ends raw)).map _=raw.map f
    rw [List.map_map]
    change raw.attach.map (f ∘ Subtype.val)=raw.map f
    rw [←List.map_map,List.attach_map_subtype_val]
  constructor
  · change ((dictionary w (fields raw)).val,(numberEdges w (dictionary w (fields raw)).val raw).val)=_
    rw [dv,ev,indices]
  · change (dictionary w (fields raw)).cost+(numberEdges w (dictionary w (fields raw)).val raw).cost+4*w+5≤50*(w+1)^3
    rw [dv]
    have ca := Nat.mul_le_mul_right ((w+1)*(5*w+12)) cap
    have edges : raw.length≤w := by omega
    have cb := Nat.mul_le_mul_right ((w+1)*(10*w+24)) edges
    nlinarith

end MostLikelyDelaunay.GridSparseLabelBits
