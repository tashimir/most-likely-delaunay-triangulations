-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.WordKernel
import MostLikelyDelaunay.Classes
import Mathlib.Data.Fintype.Prod

namespace MostLikelyDelaunay.ClassesNative
open Classes FairCoins WordKernel

def NativeNP : Set Language := {L | ∃ i : WordCode,RecognizesNP (wordKernel i) L}
def NativeRP : Set Language := {L | ∃ i : WordCode,RecognizesRP (wordKernel i) L}

theorem nativeRP_subset_nativeNP : NativeRP ⊆ NativeNP := by
  rintro L ⟨i,never,often⟩
  refine ⟨i,fun x=>⟨fun hx=>(often x hx).exists_tape,?_⟩⟩
  rintro ⟨r,hr⟩
  by_contra no
  exact Bool.noConfusion ((never x no r).symm.trans hr)

def SameTrials (p q : Kernel Word List.length) : Prop :=
  ∀ x b,count (fun t=>p.accept x t=b)*2^(q.bits x)=count (fun t=>q.accept x t=b)*2^(p.bits x)

private theorem count_as_card {n : ℕ} (e : Tape n→Prop) [Fintype {r // e r}] :
    count e = Fintype.card {r // e r} := by
  classical
  exact (Fintype.card_subtype e).symm

theorem same_trials_of_padding {p q : Kernel Word List.length}
    (padded : ∀ x,∃ k,∃ split : Tape (q.bits x) ≃ Tape (p.bits x) × Tape k,
      ∀ t,q.accept x t=p.accept x (split t).1) : SameTrials p q := by
  classical
  intro x b
  obtain ⟨k,split,run⟩:=padded x
  let source := fun t=>p.accept x t=b
  let target := fun t=>q.accept x t=b
  let restrict : {t // target t} ≃ {r // source r} × Tape k := {
    toFun := fun t=>(⟨(split t.val).1,(run t.val).symm.trans t.property⟩,(split t.val).2)
    invFun := fun z=>⟨split.symm (z.1.val,z.2), by
      change q.accept x _=b
      rw [run,split.apply_symm_apply]
      exact z.1.property⟩
    left_inv := fun t=>by apply Subtype.ext; exact split.symm_apply_apply _
    right_inv := fun z=>by cases z with
                           | mk r tail=>simp [split.apply_symm_apply] }
  have whole:=Fintype.card_congr split
  rw [tapes,Fintype.card_prod,tapes,tapes] at whole
  have selected : count target = count source * 2^k := by
    have h:=Fintype.card_congr restrict
    rw [Fintype.card_prod,tapes] at h
    exact (count_as_card target).trans (h.trans (congrArg (·*2^k) (count_as_card source).symm))
  change count source * _=count target * _
  rw [whole,selected]
  ring

private theorem impossible_iff {n : ℕ} {e : Tape n→Prop} : count e=0 ↔ ∀ t,¬e t := by
  classical
  constructor
  · intro zero t ht
    have pos:0<count e:=Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
    omega
  · intro h
    simp [count,h]

theorem SameTrials.transfer {p q : Kernel Word List.length} (same : SameTrials p q) {L : Language}
    (h : RecognizesRP p L) : RecognizesRP q L := by
  constructor
  · intro x hx t
    have z : count (fun r=>p.accept x r=true)=0 := impossible_iff.mpr (by
      intro r;rw [h.1 x hx r];decide)
    have d:=same x true
    rw [z,Nat.zero_mul] at d
    have pos : 0<(2:ℕ)^(p.bits x) := by positivity
    have qzero : count (fun r=>q.accept x r=true)=0 := (Nat.mul_eq_zero.mp d.symm).resolve_right (by omega)
    cases e:q.accept x t with
    | false=>rfl
    | true=>exact False.elim ((impossible_iff.mp qzero t) e)
  · intro x hx
    have enough:=h.2 x hx
    unfold Half at *
    have scale:=Nat.mul_le_mul_right (2^(q.bits x)) enough
    have eq:=same x true
    have rewriteR : 2*count (fun r=>p.accept x r=true)*2^(q.bits x)
        = (2*count (fun r=>q.accept x r=true))*2^(p.bits x) := by
      rw [Nat.mul_assoc,eq,←Nat.mul_assoc]
    rw [rewriteR,Nat.mul_comm (2^(p.bits x)) (2^(q.bits x))] at scale
    exact Nat.le_of_mul_le_mul_right scale (by positivity)

def NativeHard {X : Type} {s : X→ℕ} (B : Basis X s) (yes : X→Prop) : Prop :=
  ∀ L∈NativeNP,∃ r:B.MapCode,∀ x,x∈L ↔ yes (((B.toGraph r).run x).val)

def Compilation {X : Type} {s : X→ℕ} (B : Basis X s) : Prop :=
  ∀ (f : B.MapCode) (i : B.GraphCode),∃ j : WordCode,
    SameTrials ((B.graph i).pullback (B.toGraph f)) (wordKernel j)

theorem native_to_macroRP {X : Type} {s : X→ℕ} (B : Basis X s) (yes : X→Prop)
    (sourceHard : NativeHard B yes) (i : B.GraphCode)
    (never : ∀ x,¬yes x → ∀ t,(B.graph i).accept x t=false)
    (often : ∀ x,yes x → TwoThirds (fun t=>(B.graph i).accept x t=true)) :
    NativeNP ⊆ RP B := by
  intro L h
  obtain ⟨f,exactly⟩:=sourceHard L h
  refine ⟨.graph f i,?_,?_⟩
  · intro x hx t
    exact never _ (fun y=>hx ((exactly x).2 y)) t
  · intro x hx
    exact half_of_twoThirds (often _ ((exactly x).1 hx))

theorem collapse {X : Type} {s : X→ℕ} (B : Basis X s) (yes : X→Prop)
    (sourceHard : NativeHard B yes) (compiles : Compilation B) (i : B.GraphCode)
    (never : ∀ x,¬yes x → ∀ t,(B.graph i).accept x t=false)
    (often : ∀ x,yes x → TwoThirds (fun t=>(B.graph i).accept x t=true)) :
    NativeNP=NativeRP := by
  apply Set.Subset.antisymm _ nativeRP_subset_nativeNP
  intro L h
  obtain ⟨f,exactly⟩:=sourceHard L h
  obtain ⟨j,same⟩:=compiles f i
  refine ⟨j,same.transfer ⟨?_,?_⟩⟩
  · intro x hx t
    exact never _ (fun y=>hx ((exactly x).2 y)) t
  · intro x hx
    exact half_of_twoThirds (often _ ((exactly x).1 hx))

end MostLikelyDelaunay.ClassesNative
