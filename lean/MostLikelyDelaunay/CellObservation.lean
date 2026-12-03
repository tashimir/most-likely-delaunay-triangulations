-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.LocalFaces

namespace MostLikelyDelaunay.CellObservation

open IncirclePolynomial LocalCircumdisk LocalFaces ReadDecoder

theorem recode (faces : Bool → Bool → Bool) (signAC : Bool) :
    cellSign (fun s side => faces (s == signAC) side) =
      (cellSign faces).map (fun ac => ac == signAC) := by
  cases signAC <;> cases h₁ : faces false false <;> cases h₂ : faces false true <;>
    cases h₃ : faces true false <;> cases h₄ : faces true true <;> simp [cellSign,h₁,h₂,h₃,h₄]

theorem labelled_sign {L : Type*} [DecidableEq L] (loc : L → Point) {S T : Finset L}
    (hst : S ⊆ T) (v : Fin 4 → L) (mem : ∀ i, v i ∈ S) {w : ℝ} (signAC : Bool) :
    let a := loc (v 0)
    let b := loc (v 1)
    let c := loc (v 2)
    let d := loc (v 3)
    let bit := decide (w*incircle a b c d < 0) == signAC
    let read := cellSign (fun s side =>
      decide (labelledFace v (s == signAC) side ∈ labelledTriangles loc T))
    0 < w*orient a b c → 0 < w*orient a c d → 0 < w*orient a b d → 0 < w*orient b c d →
    (∀ x ∈ loc '' (S : Set L), x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      Outside a b c x ∧ Outside a c d x ∧ Outside a b d x ∧ Outside b c d x) →
    w*incircle a b c d ≠ 0 →
    circumdisk a b c ⊆ {x | normSq x < (11/10:ℝ)^2} →
    circumdisk a b d ⊆ {x | normSq x < (11/10:ℝ)^2} →
    (∀ z, read = some z → z = bit) ∧
      (read = none → ∃ i ∈ T, i ∉ S ∧ normSq (loc i) < (11/10:ℝ)^2) := by
  intro a b c d bit read o₁ o₂ o₃ o₄ ext hn disk₁ disk₂
  let raw diag side := decide (labelledFace v diag side ∈ labelledTriangles loc T)
  have conv : read = (cellSign raw).map (fun ac => ac == signAC) := recode raw signAC
  have consistent := labelled_read_consistent loc hst v mem o₁ o₂ o₃ o₄ ext hn
  have alt := labelled_read_or_near loc hst v mem o₁ o₂ o₃ o₄ ext hn disk₁ disk₂
  constructor
  · intro z hz
    rw [conv] at hz
    cases eq : cellSign raw with
    | none => simp [eq] at hz
    | some ac =>
      have h := consistent ac eq
      simpa [eq,h,bit] using hz.symm
  · intro noneSeen
    rcases alt with correct | near
    · change cellSign raw = _ at correct
      rw [conv,correct] at noneSeen
      contradiction
    · exact near

end MostLikelyDelaunay.CellObservation
