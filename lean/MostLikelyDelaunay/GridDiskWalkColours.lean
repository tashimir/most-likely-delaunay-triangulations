-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskCycleColours

namespace MostLikelyDelaunay.GridDiskWalkColours
open GridDiskCycleColours GridDiskParity

variable {V E F : Type*} [DecidableEq E] (G : GraphData V E)

private theorem unit_parity (xs : List E) (nd : xs.Nodup) (e : E) :
    parity (fun a => decide (a=e)) xs=decide (e∈xs) := by
  induction xs with
  | nil => simp [parity]
  | cons a xs ih =>
    rw [parity,ih (List.nodup_cons.mp nd).2]
    by_cases eq : a=e
    · subst e; simp [(List.nodup_cons.mp nd).1]
    · simp [eq,Ne.symm eq]

def mark : List E → E → Bool
  | [],_ => false
  | a::xs,e => xor (decide (e=a)) (mark xs e)

inductive Trail : V → List E → V → Prop
  | stop (v : V) : Trail v [] v
  | cons {a b c : V} {e : E} {es : List E} :
      ((G.ends e=(a,b)) ∨ (G.ends e=(b,a))) → a≠b → Trail b es c → Trail a (e::es) c

variable [DecidableEq V]

omit [DecidableEq E] in
private theorem unmarked (xs : List E) : parity (fun _ => false) xs=false := by
  induction xs with
  | nil => rfl
  | cons _ _ h => rw [parity,h]; rfl

theorem trail_parity {a b : V} {es : List E} (walk : Trail G a es b) (v : V) :
    parity (mark es) (G.star v)=xor (decide (v=a)) (decide (v=b)) := by
  induction walk with
  | stop =>
    rw [Bool.xor_self]; exact unmarked _
  | @cons a b c e es ends different _ ih =>
    change parity (fun x => xor (decide (x=e)) (mark es x)) _=_
    rw [parity_diff,unit_parity _ (G.nodup _),ih]
    have loc : e∈G.star v ↔ v=a ∨ v=b := by
      rcases ends with h|h
      · rw [G.atVertex,h]
      · rw [G.atVertex,h]; exact or_comm
    by_cases va : v=a <;> by_cases vb : v=b <;> simp_all

theorem closed_even {a : V} {es : List E} (walk : Trail G a es a) : G.Even (mark es) :=
  fun v => (trail_parity G walk v).trans (Bool.xor_self _)

def Flanks (sides : E → F × F) (x : F) : List E → F → Prop
  | [],z => x=z
  | e::es,z => ∃ y,(sides e=(x,y) ∨ sides e=(y,x)) ∧ Flanks sides y es z

omit [DecidableEq E] in
theorem ring_cancels (sides : E → F × F) (c : F → Bool) {es : List E} {x z : F}
    (h : Flanks sides x es z) : parity (jump sides c) es=xor (c x) (c z) := by
  induction es generalizing x with
  | nil => change x=z at h; subst z; simp [parity]
  | cons e es ih =>
    obtain ⟨y,side,rest⟩ := h
    rw [parity,ih rest]
    rcases side with eq|eq <;> simp only [jump,eq] <;>
      cases c x <;> cases c y <;> cases c z <;> rfl

omit [DecidableEq V] [DecidableEq E] in

theorem local_even (sides : E → F × F) (link : ∀ v,∃ x,Flanks sides x (G.star v) x)
    (c : F → Bool) : G.Even (jump sides c) := fun v => by
  obtain ⟨x,h⟩ := link v
  rw [ring_cancels sides c h,Bool.xor_self]

end MostLikelyDelaunay.GridDiskWalkColours
