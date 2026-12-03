-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GeometryFields

namespace MostLikelyDelaunay.GeometryFields
open OrthogonalVisibility Probability IncircleStability

theorem off_label {D : Bars n m} (H : GridCellContactModel.Contacts D) {B I : Type*}
    [Fintype B] [DecidableEq I] (t u field : B→ℚ) (lab : B→Slots D→I)
    (i : I) (absent : ∀ b a,lab b a≠i) : globalOffset H t u field lab i=0 := by
  simp [globalOffset,absent]

private theorem amount_bound {D : Bars n m} (H : GridCellContactModel.Contacts D) {field : ℚ}
    (hf : |field|≤1) (a : Slots D) : |amount H field a|≤1 := by
  rcases a with (a|a)|(a|(e|e)) <;> simp only [amount] <;> try norm_num
  split <;> simp_all

theorem global_bound {D : Bars n m} (H : GridCellContactModel.Contacts D) {B I : Type*}
    [Fintype B] [DecidableEq I] (t u field : B→ℚ) (lab : B→Slots D→I)
    (inj : Function.Injective (fun p : Σ _ : B,Slots D => lab p.1 p.2)) (hf : ∀ b,|field b|≤1) (i : I) :
    Box 1 (GridCurves.realPoint (globalOffset H t u field lab i)) := by
  classical
  by_cases hit : ∃ b a,lab b a=i
  · obtain ⟨b,a,rfl⟩:=hit
    rw [on_label H t u field lab inj]
    let p := offset H (t b) (u b) (field b) a
    have nh : ‖complexOf p‖≤1 := by
      rw [show complexOf p=_ from offset_eq ..,norm_smul,direction_unit,mul_one,Real.norm_eq_abs]
      exact_mod_cast amount_bound H (hf b) a
    exact ⟨(Complex.abs_re_le_norm (complexOf p)).trans nh,(Complex.abs_im_le_norm (complexOf p)).trans nh⟩
  · push Not at hit;rw [off_label _ _ _ _ _ _ hit];simp [Box,GridCurves.realPoint]

end MostLikelyDelaunay.GeometryFields
