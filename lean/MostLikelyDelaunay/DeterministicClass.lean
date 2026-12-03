-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ClassesNative

namespace MostLikelyDelaunay.DeterministicClass
open Classes FairCoins WordKernel ClassesNative

theorem count_of_forall {n : ℕ} {event : Tape n→Prop} (h : ∀ t,event t) : count event=2^n := by
  classical
  unfold count
  rw [Finset.filter_true_of_mem (fun t _=>h t),Finset.card_univ,tapes]

theorem twoThirds_of_forall {n : ℕ} {event : Tape n→Prop} (h : ∀ t,event t) : TwoThirds event := by
  unfold TwoThirds
  rw [count_of_forall h]
  omega

theorem ofFn_eq_nil {n : ℕ} (t : Tape n) (zero : n=0) : List.ofFn t=[] :=
  List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn];exact zero)

def RecognizesP {Y : Type} {s : Y→ℕ} (p : Kernel Y s) (L : Set Y) : Prop :=
  (∀ x,p.bits x=0) ∧ ∀ x t,p.accept x t=true ↔ x∈L

def NativeP : Set Language := {L | ∃ i : WordCode,RecognizesP (wordKernel i) L}

theorem RecognizesP.recognizesRP {Y : Type} {s : Y→ℕ} {p : Kernel Y s} {L : Set Y}
    (h : RecognizesP p L) : RecognizesRP p L := by
  refine ⟨fun x no t=>?_,fun x yes=>?_⟩
  · cases e:p.accept x t with
    | false=>rfl
    | true=>exact absurd ((h.2 x t).1 e) no
  · unfold Half
    rw [count_of_forall (fun t=>(h.2 x t).2 yes)]
    omega

theorem RecognizesP.recognizesNP {Y : Type} {s : Y→ℕ} {p : Kernel Y s} {L : Set Y}
    (h : RecognizesP p L) : RecognizesNP p L :=
  fun x=>⟨fun yes=>⟨fun _=>false,(h.2 x _).2 yes⟩,fun ⟨t,ht⟩=>(h.2 x t).1 ht⟩

theorem nativeP_subset_nativeRP : NativeP ⊆ NativeRP := fun _ ⟨i,h⟩=>⟨i,h.recognizesRP⟩

theorem nativeP_subset_nativeNP : NativeP ⊆ NativeNP := fun _ ⟨i,h⟩=>⟨i,h.recognizesNP⟩

theorem accept_of_zero {i : WordCode} {x : Word} (t : Tape ((wordKernel i).bits x))
    (zero : (wordKernel i).bits x=0) :
    (wordKernel i).accept x t=(WordMachine.execute i.machine x []).val.headD false := by
  change (WordMachine.execute i.machine x (List.ofFn t)).val.headD false=_
  rw [ofFn_eq_nil t zero]

theorem mem_nativeP_iff {L : Language} : L∈NativeP ↔
    ∃ m : WordMachine.Machine,∀ x,x∈L ↔ (WordMachine.execute m x []).val.headD false=true := by
  constructor
  · rintro ⟨i,zero,decides⟩
    refine ⟨i.machine,fun x=>?_⟩
    have h:=decides x (fun _=>false)
    rw [accept_of_zero _ (zero x)] at h
    exact h.symm
  · rintro ⟨m,decides⟩
    refine ⟨⟨m,.k 0⟩,fun _=>rfl,fun x t=>?_⟩
    rw [accept_of_zero t rfl]
    exact (decides x).symm

def silent : WordMachine.Machine := ⟨0,[],0⟩

theorem empty_mem_nativeP : (∅ : Language)∈NativeP := by
  refine mem_nativeP_iff.2 ⟨silent,fun x=>?_⟩
  have e : (WordMachine.execute silent x []).val=[] := rfl
  rw [e]
  simp

theorem collapse_rp (h : NativeNP=NativeP) : NativeNP=NativeRP ∧ NativeRP=NativeP := by
  have rp : NativeRP=NativeP := by
    apply Set.Subset.antisymm _ nativeP_subset_nativeRP
    intro L hL
    rw [←h]
    exact nativeRP_subset_nativeNP hL
  exact ⟨h.trans rp.symm,rp⟩

end MostLikelyDelaunay.DeterministicClass
