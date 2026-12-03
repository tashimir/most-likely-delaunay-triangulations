-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.GraphSearch
import MostLikelyDelaunay.GraphCompare
import MostLikelyDelaunay.Verify

namespace MostLikelyDelaunay.GraphWitness
open WordMachine GridEdgeListProducer GridSparseLabelBits GridSparseLabels Original

def member (n : ℕ) (xs : List ℕ) : Bool :=
  (execute GraphSearch.machine n.bits (Words.encode xs)).val.headD false

theorem member_spec (n : ℕ) (xs : List ℕ) : member n xs=decide (n∈xs) := by
  simp [member,GraphSearch.execute_names]

def distinctCount : List ℕ→ℕ
  | []=>0
  | n::xs=>distinctCount xs+(if member n xs then 0 else 1)

theorem count_spec (xs : List ℕ) : distinctCount xs=xs.toFinset.card := by
  induction xs with
  | nil=>rfl
  | cons n ns ih=>
    by_cases h:n∈ns
    · simp [distinctCount,member_spec,h,ih]
    · simp [distinctCount,member_spec,h,ih]

def allowed (xs : List ℕ) (e : Arc) : Bool := !(member e.1 xs && member e.2 xs)

theorem edge_spec (xs : List ℕ) (e : Arc) :
    allowed xs e=true ↔ ¬(e.1∈xs ∧ e.2∈xs) := by
  by_cases h:e.1∈xs <;> simp [allowed,member_spec,h]

def check (raw : List Arc) (k : ℕ) (xs : List ℕ) : Bool :=
  xs.all (fun n=>member n (fields raw)) && raw.all (allowed xs) &&
  (execute GraphCompare.machine k.bits (distinctCount xs).bits).val.headD false

theorem check_agrees (raw : List Arc) (k : ℕ) (xs : List ℕ) :
    check raw k xs=(Verify.check raw k xs).val := by
  apply Bool.eq_iff_iff.mpr
  rw [Verify.check_iff]
  simp only [check,GraphCompare.execute_threshold,List.headD_cons,decide_eq_true_eq,
    Bool.and_eq_true,List.all_eq_true,member_spec,edge_spec,independent,List.mem_toFinset,count_spec]
  simp [fields,names]

end MostLikelyDelaunay.GraphWitness
