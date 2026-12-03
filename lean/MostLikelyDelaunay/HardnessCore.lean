-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ClassesNative
import MostLikelyDelaunay.MachineModel
import MostLikelyDelaunay.OneCallDecision
import MostLikelyDelaunay.Compose
import MostLikelyDelaunay.KeepLeft

namespace MostLikelyDelaunay.HardnessCore
open WordMachine ClassesNative ClassesEncoding

abbrev Relation := Classes.Word → Classes.Word → Prop

def OneCall (L : Classes.Language) (R : Relation) : Prop :=
  ∃ (ask tell : Machine) (A b : ℕ), ∀ x : Word,
    (execute ask x []).val.length+(execute ask x []).cost≤A*(x.length+1)^b ∧
    (∃ r, R (execute ask x []).val r ∧ r.length≤A*(x.length+1)^b) ∧
    ∀ r, R (execute ask x []).val r →
      (x∈L ↔ (execute tell x r).val.headD false=true) ∧
      (execute tell x r).val.length+(execute tell x r).cost≤A*(x.length+r.length+1)^b

def SearchHard (R : Relation) : Prop := ∀ L∈NativeNP, OneCall L R

def SourceOneCall (R : Relation) : Prop :=
  ∃ (ask tell : Machine) (A b : ℕ), ∀ w : Word, Legal w →
    (∃ r, R (execute ask w []).val r ∧ r.length≤A*(w.length+1)^b) ∧
    ∀ r, R (execute ask w []).val r →
      ((execute tell w r).val.headD false=true ↔ Verify.Yes (decode w).val.1 (decode w).val.2)

private theorem mono {a A e E n : ℕ} (ha : a≤A) (he : e≤E) : a*(n+1)^e≤A*(n+1)^E :=
  Nat.mul_le_mul ha (Nat.pow_le_pow_right (Nat.succ_pos n) he)

private theorem after {u v C d A b : ℕ} (hu : u≤C*(v+1)^d) : A*(u+1)^b≤A*(C+1)^b*(v+1)^(d*b) := by
  have one : 1≤(v+1)^d := Nat.one_le_pow _ _ (Nat.succ_pos v)
  have h : u+1≤(C+1)*(v+1)^d := by rw [Nat.add_mul,Nat.one_mul];omega
  calc A*(u+1)^b≤A*((C+1)*(v+1)^d)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _=A*(C+1)^b*(v+1)^(d*b) := by rw [mul_pow,←pow_mul,Nat.mul_assoc]

theorem compose {R : Relation} (hard : NativeHard MachineModel.basis OneCallDecision.yes)
    (red : SourceOneCall R) : SearchHard R := by
  intro L member
  obtain ⟨m,decides⟩:=hard L member
  obtain ⟨ask,tell,A,b,red⟩:=red
  obtain ⟨Ca,da,askCost⟩:=WordMachine.cost (Compose.machine m.val ask)
  obtain ⟨Ct,dt,tellCost⟩:=WordMachine.cost (Compose.machine m.val tell)
  obtain ⟨Cm,dm,mapCost⟩:=WordMachine.cost m.val
  refine ⟨Compose.machine m.val ask,Compose.machine m.val tell,
    Ca+A*(Cm+1)^b+Ct,da+dm*b+dt,fun x=>⟨?_,?_,fun r ok=>⟨?_,?_⟩⟩⟩
  · have h:=askCost x []
    rw [List.length_nil,Nat.add_zero] at h
    exact h.trans (mono (by omega) (by omega))
  · obtain ⟨r,ok,short⟩:=(red (execute m.val x []).val (m.property x)).1
    refine ⟨r,by rw [Compose.exact_result];exact ok,?_⟩
    have h:=mapCost x []
    rw [List.length_nil,Nat.add_zero] at h
    have w : (execute m.val x []).val.length≤Cm*(x.length+1)^dm := by omega
    exact (short.trans (after w)).trans (mono (by omega) (by omega))
  · rw [Compose.exact_result] at ok
    rw [decides x,Compose.exact_result]
    exact ((red (execute m.val x []).val (m.property x)).2 r ok).symm
  · exact (tellCost x r).trans (mono (by omega) (by omega))

theorem decide_of_solver {R : Relation} (hard : SearchHard R) (solver : Machine)
    (solves : ∀ q,(∃ r,R q r) → R q (execute solver q []).val) :
    ∀ L∈NativeNP,∃ m : Machine,∀ x,x∈L ↔ (execute m x []).val.headD false=true := by
  intro L member
  obtain ⟨ask,tell,_,_,H⟩:=hard L member
  refine ⟨KeepLeft.machine (Compose.machine ask solver) tell,fun x=>?_⟩
  obtain ⟨-,⟨r,ok,-⟩,right⟩:=H x
  rw [KeepLeft.exact_result,Compose.exact_result]
  exact (right _ (solves _ ⟨r,ok⟩)).1

theorem empty_mem : (∅ : Classes.Language)∈NativeNP := by
  refine ⟨⟨⟨0,[],0⟩,.k 0⟩,fun x=>?_⟩
  simp only [Set.mem_empty_iff_false,false_iff,not_exists]
  intro t
  change ¬(execute ⟨0,[],0⟩ x (List.ofFn t)).val.headD false=true
  simp [execute,simulate,clock,start]

theorem not_searchHard_bot : ¬SearchHard (fun _ _=>False) := by
  intro h
  obtain ⟨_,_,_,_,H⟩:=h ∅ empty_mem
  obtain ⟨_,no,_⟩:=(H []).2.1
  exact no

end MostLikelyDelaunay.HardnessCore
