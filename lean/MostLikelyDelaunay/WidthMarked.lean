-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.WidthCell
import MostLikelyDelaunay.GeometryFieldBounds

namespace MostLikelyDelaunay.WidthMarked
open GridCurves CellRealization RationalClearanceBits GeometryLabels
open Probability GeometryFields OrthogonalVisibility

private theorem zero_width (B : ℕ) : bounded 0 B :=
  CompletionBudget.bounded_mono (show bounded (0:ℚ) 0 by unfold bounded;decide +kernel) (Nat.zero_le B)

private theorem neg_width {θ : ℚ} {B : ℕ} (h : bounded θ B) : bounded (-θ) B := by
  simpa only [bounded,RationalClearance.height,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,
    Int.natAbs_neg] using h

theorem slot_offset {D : Bars n m} (H : GridCellContactModel.Contacts D) (t u θ : ℚ)
    (a : Slots D) {B : ℕ} (field : bounded θ B)
    (hp : pointBound (site (actualCell D t u (owner D a).1) (owner D a).2) B) :
    pointBound (offset H t u θ a) (3*B+2) := by
  let c := actualCell D t u (owner D a).1
  let i := (owner D a).2
  let p := site c i
  let o : ℤ×ℤ := (2*c.pos.1,2*c.pos.2)
  have oeq : ((o.1:ℚ),(o.2:ℚ))=centre c.pos := by simp [o,centre]
  have unit := vertices_unit c (x:=p) (List.getElem_mem ..)
  change (p.1-(centre c.pos).1)^2+(p.2-(centre c.pos).2)^2=1 at unit
  have ux : |(centre c.pos).1-p.1|≤1 := by
    rw [abs_le]
    constructor <;> nlinarith only [unit,sq_nonneg (p.2-(centre c.pos).2)]
  have uy : |(centre c.pos).2-p.2|≤1 := by
    rw [abs_le]
    constructor <;> nlinarith only [unit,sq_nonneg (p.1-(centre c.pos).1)]
  have amountBound : bounded (amount H θ a) B := by
    rcases a with (a|a)|(a|(e|e)) <;> simp only [amount] <;> first | exact zero_width _ | split <;> first | exact field | exact zero_width _
  have h := WidthCoordinates.field_offset p o hp (neg_width amountBound)
    (by simpa only [o,centre,Int.cast_mul,Int.cast_ofNat] using And.intro ux uy)
  rw [oeq,neg_smul,←smul_neg,neg_sub] at h
  exact h

theorem global {D : Bars n m} (H : GridCellContactModel.Contacts D)
    {J I : Type*} [Fintype J] [DecidableEq I] (t u θ : J→ℚ)
    (lab : J→Slots D→I) (inj : Function.Injective (fun x : Σ _ : J,Slots D => lab x.1 x.2))
    {B : ℕ} (fields : ∀ b,bounded (θ b) B)
    (hp : ∀ b a,pointBound (site (actualCell D (t b) (u b) (owner D a).1) (owner D a).2) B)
    (i : I) : pointBound (globalOffset H t u θ lab i) (3*B+2) := by
  classical
  by_cases mem : ∃ b a,lab b a=i
  · obtain ⟨b,a,rfl⟩:=mem
    rw [on_label H t u θ lab inj]
    exact slot_offset H _ _ _ a (fields b) (hp b a)
  · push Not at mem
    rw [off_label H t u θ lab i mem]
    exact ⟨zero_width _,zero_width _⟩

end MostLikelyDelaunay.WidthMarked
