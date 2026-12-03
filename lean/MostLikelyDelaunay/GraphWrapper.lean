-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.RandomizedBridge

namespace MostLikelyDelaunay.GraphWrapper
open WordMachine MachineModel RandomizedBridge ClassesEncoding TrialTable

def source (f : MapCode) (x : Word) := (execute f.val x []).val

def rawQuery (i : GraphCode) (w : Word) :=
  CompletionBudget.tape (RepeatedConstruction.prepare i.constants i.degree (decode w).val.1).val.1

def rawBits (i : GraphCode) (w : Word) := i.algorithm.randClock.atN (rawQuery i w).length

def rawAnswer (i : GraphCode) (w r : Word) :=
  let a:=(decode w).val
  let pkt:=(RepeatedConstruction.prepare i.constants i.degree a.1).val
  let reply:=(execute i.algorithm.machine (CompletionBudget.tape pkt.1) (r.take (rawBits i w))).val
  (OneCallDecision.decideReply a.1 a.2 pkt.2 (FaceWire.decode reply).val).val

theorem source_answer (f : MapCode) (i : GraphCode) (x r : Word) :
    rawAnswer i (source f x) r=answer f i x r := rfl

theorem source_bits (f : MapCode) (i : GraphCode) (x : Word) :
    rawBits i (source f x)=seedBits i (mapped f x) := rfl

def maxOver (f : Word→ℕ) (k : ℕ) (prefixRev : Word) : ℕ :=
  match k with
  | 0=>f prefixRev.reverse
  | n+1=>max (f prefixRev.reverse) (max (maxOver f n (false::prefixRev)) (maxOver f n (true::prefixRev)))

theorem fits (f : Word→ℕ) (k : ℕ) (acc w : Word) (h : w.length≤k) :
    f (acc.reverse++w)≤maxOver f k acc := by
  induction k generalizing acc w with
  | zero=>have eq:w=[]:=List.length_eq_zero_iff.mp (by omega)
          simp [eq,maxOver]
  | succ k ih=>
    cases w with
    | nil=>simp only [List.append_nil,maxOver];exact Nat.le_max_left ..
    | cons b bs=>
      have small:=ih (b::acc) bs (by simpa using h)
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at small
      cases b
      · exact small.trans ((Nat.le_max_left ..).trans (Nat.le_max_right ..))
      · exact small.trans ((Nat.le_max_right ..).trans (Nat.le_max_right ..))

def dataTree (i : GraphCode) (k : ℕ) : Tree :=
  FiniteReader.branch false (fun w=>FiniteReader.branch true
    (fun r=>.result (rawAnswer i w r)) (maxOver (rawBits i) k []) []) k []

theorem table_answer (i : GraphCode) (k : ℕ) (w r : Word) (h : w.length≤k) :
    (execute (TrialTable.machine (dataTree i k)) w r).val=[rawAnswer i w r] := by
  let b:=maxOver (rawBits i) k []
  have bound:rawBits i w≤b:=by simpa [b] using fits (rawBits i) k [] w h
  rw [execute_tree]
  simp only [dataTree,FiniteReader.walk_x,FiniteReader.walk_r,List.reverse_nil,List.nil_append,
    List.take_of_length_le h,walk]
  change rawBits i w≤maxOver (rawBits i) k [] at bound
  unfold rawAnswer
  simp only [List.take_take, Nat.min_eq_left bound]

end MostLikelyDelaunay.GraphWrapper
