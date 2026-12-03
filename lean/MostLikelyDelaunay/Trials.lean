-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ClassesNative

namespace MostLikelyDelaunay.Trials
open Classes ClassesNative FairCoins

theorem probability {p q : Kernel Word List.length} (same : SameTrials p q) (x : Word) (b : Bool) :
    (count (fun t=>p.accept x t=b):ℚ)/(2:ℚ)^(p.bits x)=
    (count (fun t=>q.accept x t=b):ℚ)/(2:ℚ)^(q.bits x) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast same x b

theorem success {p q : Kernel Word List.length} (same : SameTrials p q) (x : Word) :
    TwoThirds (fun t=>p.accept x t=true) ↔ TwoThirds (fun t=>q.accept x t=true) := by
  rw [twoThirds_iff_probability,twoThirds_iff_probability,probability same x true]

theorem negative {p q : Kernel Word List.length} (same : SameTrials p q) (x : Word)
    (rejects : ∀ t,p.accept x t=false) : ∀ t,q.accept x t=false := by
  classical
  have zero : count (fun t=>p.accept x t=true)=0 := by simp [count,rejects]
  have eq:=same x true
  rw [zero,Nat.zero_mul] at eq
  have h : count (fun t=>q.accept x t=true)=0:=(Nat.mul_eq_zero.mp eq.symm).resolve_right (by positivity)
  intro t
  cases e:q.accept x t with
  | false=>rfl
  | true=>
    have witness {n : ℕ} (event : Tape n→Prop) (r : Tape n) (hr : event r) : 0<count event := by
      unfold count
      exact Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩
    have pos:=witness (fun s=>q.accept x s=true) t e
    omega

end MostLikelyDelaunay.Trials
