-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskWalkColours

namespace MostLikelyDelaunay.GridDiskBoundaryCut
open GridDiskCycleColours GridDiskWalkColours

variable {E F : Type*}

def SideOf (sides : E → F × F) (e : E) (x y : F) :=
  sides e=(x,y) ∨ sides e=(y,x)

private theorem edge_diff (sides : E → F × F) (c : F → Bool) (e : E)
    {x y : F} (h : SideOf sides e x y) : xor (c x) (c y)=jump sides c e := by
  rcases h with h|h
  · simp [jump,h]
  · simp [jump,h,Bool.xor_comm]

theorem fan_constant (sides : E → F × F) (c : F → Bool) {es : List E} {x y : F}
    (walk : Flanks sides x es y) (zero : ∀ e∈es,jump sides c e=false) :
    c x=c y ∧ ∀ e∈es,c (sides e).1=c x ∧ c (sides e).2=c x := by
  induction es generalizing x with
  | nil => change x=y at walk; subst y; simp
  | cons e es ih =>
    obtain ⟨z,step,rest⟩ := walk
    have equal : c x=c z := by
      have h := (edge_diff sides c e step).trans (zero _ (by simp))
      simpa using h
    have tail := ih rest (fun a mem => zero _ (List.mem_cons_of_mem _ mem))
    refine ⟨equal.trans tail.1,?_⟩
    intro a mem
    rcases List.mem_cons.mp mem with rfl|inner
    · rcases step with h|h <;> simp [h,equal]
    · simpa only [equal] using tail.2 _ inner

theorem forbid_shared_chord (sides : E → F × F) (c : F → Bool) (exterior : F)
    {left right chord : E} {a b x y : F} {ls rs : List E}
    (enter : SideOf sides left exterior a) (leave : SideOf sides right exterior b)
    (fanA : Flanks sides a ls x) (fanB : Flanks sides b rs y)
    (cutA : jump sides c left=true) (cutB : jump sides c right=false)
    (clearA : ∀ e∈ls,jump sides c e=false) (clearB : ∀ e∈rs,jump sides c e=false)
    (through : chord∈ls) (back : chord∈rs) : False := by
  have p := (fan_constant sides c fanA clearA).2 _ through
  have q := (fan_constant sides c fanB clearB).2 _ back
  have agree := p.1.symm.trans q.1
  have flip := (edge_diff sides c left enter).trans cutA
  have stay := (edge_diff sides c right leave).trans cutB
  rw [agree,stay] at flip
  contradiction

end MostLikelyDelaunay.GridDiskBoundaryCut
