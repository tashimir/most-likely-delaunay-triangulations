-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.Enumerated
import MostLikelyDelaunay.CounterTable
import Mathlib.Data.Nat.Pairing

namespace MostLikelyDelaunay.GeomTable
open GridEdgeListProducer SingleConstruction
abbrev Entry := Enumerated.Entry
abbrev scale := Enumerated.scale

def key (cap r : ℕ) := Nat.pair cap r

theorem key_components (cap r : ℕ) : (key cap r).unpair=(cap,r) := Nat.unpair_pair ..

theorem key_bound (cap r : ℕ) : key cap r ≤ (cap+r+1)^2 := by
  unfold key Nat.pair
  split <;> nlinarith only [Nat.zero_le (cap^2),Nat.zero_le (r^2),Nat.zero_le (cap*r),Nat.zero_le cap,Nat.zero_le r]

def copies (xs : List α) : ℕ→List α
  | 0=>[]
  | r+1=>xs++copies xs r

theorem length_copies (xs : List α) (r : ℕ) : (copies xs r).length=r*xs.length := by
  induction r with
  | zero=>simp [copies]
  | succ r ih=>simp [copies,ih,Nat.succ_mul,Nat.add_comm]

theorem mem_copy {xs : List α} {r : ℕ} {a : α} (h : a∈copies xs r) : a∈xs := by
  induction r with
  | zero=>simp [copies] at h
  | succ r ih=>exact (List.mem_append.mp h).elim id ih

def table (code : ℕ) := copies (Enumerated.table code.unpair.1) code.unpair.2
theorem length_table (code : ℕ) :
    (table code).length=code.unpair.2*(Enumerated.table code.unpair.1).length := length_copies ..

theorem length_key (cap r : ℕ) :
    (table (key cap r)).length=r*(Enumerated.table cap).length := by rw [length_table,key_components]

def position (xs : List α) (i : Fin r) (b : Fin xs.length) : Fin (copies xs r).length :=
  ⟨i.val*xs.length+b.val,by
    rw [length_copies]
    have le:=Nat.mul_le_mul_right xs.length (show i.val+1≤r from i.isLt)
    rw [Nat.succ_mul] at le
    omega⟩

theorem get_position (xs : List α) (i : Fin r) (b : Fin xs.length) :
    (copies xs r).get (position xs i b)=xs.get b := by
  induction r with
  | zero=>exact Fin.elim0 i
  | succ r ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · change (xs++copies xs r)[0*xs.length+b.val]'(position xs (0:Fin (r+1)) b).isLt=_
      simp [List.get_eq_getElem,b.isLt]
    · have validIndex : (j.val+1)*xs.length+b.val<(xs++copies xs r).length := (position xs j.succ b).isLt
      change (xs++copies xs r)[(j.val+1)*xs.length+b.val]'validIndex=_
      rw [List.getElem_append_right (as:=xs) (bs:=copies xs r) (i:=(j.val+1)*xs.length+b.val) (by rw [Nat.succ_mul];omega)]
      have e : (j.val+1)*xs.length+b.val-xs.length=j.val*xs.length+b.val := by rw [Nat.succ_mul];omega
      simp only [e]
      exact ih j

def copyIdx (cap r : ℕ) (i : Fin r) (b : Fin (Enumerated.table cap).length) :
    Fin (table (key cap r)).length :=
  ⟨(position (Enumerated.table cap) i b).val,by
    simpa only [table,key_components] using (position (Enumerated.table cap) i b).isLt⟩

theorem get_copyIdx (cap r : ℕ) (i : Fin r) (b : Fin (Enumerated.table cap).length) :
    (table (key cap r)).get (copyIdx cap r i b)=(Enumerated.table cap).get b := by
  simp only [table,copyIdx,key_components,List.get_eq_getElem]
  exact get_position _ i b

theorem copy_injective (cap r : ℕ) (b : Fin (Enumerated.table cap).length) :
    Function.Injective (fun i : Fin r=>copyIdx cap r i b) := by
  intro i j eq
  have h:=congrArg Fin.val eq
  change i.val*(Enumerated.table cap).length+b.val=j.val*(Enumerated.table cap).length+b.val at h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0<(Enumerated.table cap).length) (Nat.add_right_cancel h))

theorem original {code : ℕ} {q : Entry} (hq : q∈table code) : q∈Enumerated.table code.unpair.1 := mem_copy hq

theorem valid {q : Entry} (hit : q∈table code) :
    (0<scale q.1 ∧ scale q.1<1/4) ∧ (0<scale q.2.1 ∧ scale q.2.1<1/4) :=
  Enumerated.valid (mem_copy hit)

def p (raw : List Arc) (code : ℕ) : Separate.Family (table code).length :=
  fun i=>baseSites raw (scale ((table code).get i).1) (scale ((table code).get i).2.1)
def c (raw : List Arc) (code : ℕ) : Separate.Family (table code).length :=
  fun i=>baseCentres raw (scale ((table code).get i).1) (scale ((table code).get i).2.1)
def P (raw : List Arc) (code : ℕ) := Separate.records (Separate.radius (p raw code) (c raw code)) (p raw code)
def S (raw : List Arc) (code : ℕ) := Separate.records (Separate.radius (p raw code) (c raw code)) (c raw code)
def sites (raw : List Arc) (code : ℕ) := CompletionTheorem.output (P raw code) (S raw code)

def scales (code : ℕ) := (table code).map (fun e=>(scale e.1,scale e.2.1,FieldGrid.field (FieldGrid.dyadicStart (2*e.1+e.2.1)) e.2.2))

theorem map_copies (xs : List α) (r : ℕ) (f : α→β) : (copies xs r).map f=copies (xs.map f) r := by
  induction r with
  | zero=>rfl
  | succ r ih=>simp only [copies,List.map_append,ih]

theorem scales_key (cap r : ℕ) : scales (key cap r)=copies (CounterTable.scales cap) r := by
  unfold scales table;rw [key_components,map_copies,CounterTable.scales_value]

end MostLikelyDelaunay.GeomTable
