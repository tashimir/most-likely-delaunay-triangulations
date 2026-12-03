-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilityDistinct
import MostLikelyDelaunay.SingleAssembly

namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility CellRealization GridCurves VoronoiSegment
open Separate (Family radius fits mem_records separated)

def blockPoint (D : Bars n m) (t u : Fin k → ℚ) (r : ℕ) (w : Fin k × Slots D) : Point :=
  Separate.shift r w.1 (point D (t w.1) (u w.1) w.2)

theorem distinct_across (D : Bars n m) (H : GridCellContactModel.Contacts D) (t u : Fin k → ℚ)
    (ht : ∀ b,0<t b ∧ t b<1/4) (hu : ∀ b,0<u b ∧ u b<1/4)
    (ps cs : Family k) (base : ∀ b,ps b=allSites (records D (t b) (u b))) :
    Function.Injective (blockPoint D t u (radius ps cs)) := by
  rintro ⟨b,p⟩ ⟨c,q⟩ same
  by_cases e : b=c
  · subst c
    exact Prod.ext rfl ((distinct_slots D H (ht b) (hu b))
      (Separate.injective _ b same))
  · have hp : point D (t b) (u b) p∈ps b := (base b).symm ▸ selected_mem D (t b) (u b) p
    have hq : point D (t c) (u c) q∈ps c := (base c).symm ▸ selected_mem D (t c) (u c) q
    have far:=separated e (fits (ps:=ps) (cs:=cs) (.inl hp)) (fits (.inl hq))
    change 16≤sq (blockPoint D t u (radius ps cs) (b,p)) (blockPoint D t u (radius ps cs) (c,q)) at far
    rw [same] at far
    norm_num [VoronoiSegment.sq] at far

def finalSites (ps cs : Family k) := CompletionTheorem.output (Separate.records (radius ps cs) ps)
  (Separate.records (radius ps cs) cs)

theorem block_mem (D : Bars n m) (t u : Fin k → ℚ) (ps cs : Family k)
    (base : ∀ b,ps b=allSites (records D (t b) (u b)))
    (ready : ∀ b,DrawingToCells.CompletionInput (ps b) (cs b)) (w : Fin k × Slots D) :
    blockPoint D t u (radius ps cs) w∈finalSites ps cs := by
  have S:=SingleAssembly.complete.choose_spec.choose_spec ps cs ready
  apply List.mem_toFinset.mp
  apply S.1.2.1
  apply List.mem_toFinset.mpr
  exact mem_records.mpr ⟨w.1,_,(base w.1).symm ▸ selected_mem D (t w.1) (u w.1) w.2,rfl⟩

def globalLabel (D : Bars n m) (t u : Fin k → ℚ) (ps cs : Family k)
    (base : ∀ b,ps b=allSites (records D (t b) (u b)))
    (ready : ∀ b,DrawingToCells.CompletionInput (ps b) (cs b)) (b : Fin k) (p : Slots D) :
    Fin (finalSites ps cs).length :=
  ⟨(finalSites ps cs).idxOf (blockPoint D t u (radius ps cs) (b,p)),
    List.idxOf_lt_length_of_mem (block_mem D t u ps cs base ready (b,p))⟩

theorem global_inj (D : Bars n m) (H : GridCellContactModel.Contacts D) (t u : Fin k → ℚ)
    (ht : ∀ b,0<t b ∧ t b<1/4) (hu : ∀ b,0<u b ∧ u b<1/4)
    (ps cs : Family k) (base : ∀ b,ps b=allSites (records D (t b) (u b)))
    (ready : ∀ b,DrawingToCells.CompletionInput (ps b) (cs b)) :
    Function.Injective (fun w : Σ _ : Fin k,Slots D => globalLabel D t u ps cs base ready w.1 w.2) := by
  have read (b : Fin k) (a : Slots D) : (finalSites ps cs).get (globalLabel D t u ps cs base ready b a) =
      blockPoint D t u (radius ps cs) (b,a) := List.getElem_idxOf ..
  rintro ⟨b,p⟩ ⟨c,q⟩ eq
  have h:=distinct_across D H t u ht hu ps cs base
    ((read b p).symm.trans ((congrArg (finalSites ps cs).get eq).trans (read c q)))
  cases h; rfl

end MostLikelyDelaunay.Probability
