-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Registers

namespace MostLikelyDelaunay.RegisterLayout
open Registers TMTable StackTape WordMachine

structure Layout (k K : ℕ) where
  index : Fin k→Fin K
  slot : Fin K→Option (Fin k)
  find : ∀ j,slot (index j)=some j

def overlay {k K} (l : Layout k K) {α : Type} (inner : Fin k→α) (outer : Fin K→α) : Fin K→α :=
  fun j=>match l.slot j with | some i=>inner i | none=>outer j

theorem overlay_slot {k K} (l : Layout k K) {α : Type} (a : Fin k→α) (b : Fin K→α) (j : Fin k) :
    overlay l a b (l.index j)=a j := by simp only [overlay,l.find]

def instruction {s k K} (l : Layout k K) (i : Instruction s k) : Instruction s K :=
  ⟨i.next,overlay l i.ops (fun _=>.keep),i.emit⟩

def place {s k K} (l : Layout k K) (g : Code s k) : Code s K := fun q hs=>
  (g q (fun j=>hs (l.index j))).map (instruction l)

def region {s k K} (l : Layout k K) (f : Frame s k) (other : Fin K→Word) : Frame s K :=
  ⟨f.state,overlay l f.words other,f.outRev⟩

theorem action_region {s k K} (l : Layout k K) (g : Code s k) (f : Frame s k) (b : Fin K→Word) :
    action (place l g) (region l f b)=(action g f).map (instruction l) := by
  simp only [action,place,region,overlay_slot]

theorem advance_region {s k K} (l : Layout k K) (f : Frame s k) (i : Instruction s k) (b : Fin K→Word) :
    advance (region l f b) (instruction l i)=region l (advance f i) b := by
  unfold advance region instruction
  congr 1
  funext j
  unfold overlay
  cases h:l.slot j <;> simp [h,Op.apply]

theorem path {s k K} (l : Layout k K) (g : Code s k) (b : Fin K→Word) {n a z} (steps : Steps g n a z) :
    Steps (place l g) n (region l a b) (region l z b) := by
  induction steps with
  | done=>exact .done _
  | more go _ ih=>
    apply Steps.more (i:=instruction l _)
    · rw [action_region,go];rfl
    · rw [advance_region];exact ih

theorem halt {s k K} (l : Layout k K) (g : Code s k) (z : Frame s k) (b : Fin K→Word)
    (h : action g z=none) : action (place l g) (region l z b)=none := by
  rw [action_region,h];rfl

end MostLikelyDelaunay.RegisterLayout
