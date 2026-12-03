-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.DictPrimitives

namespace MostLikelyDelaunay.QueryOutput

open FaceCost DecoderBits DecoderProgram
open scoped DictPrimitives

private theorem rows_width (w : ℕ) (fs : List Face) (rs : List Row) :
    width (rows w fs rs).val.2 ≤ width rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change width (if (sign w fs r.marked).val == some true then r.name :: (rows w fs rs).val.2
        else (rows w fs rs).val.2) ≤ width r + 1 + width rs
    have name : width r.name ≤ width r := by
      change width r.name ≤ width r.name + (width r.marked + width r.cycle + 1) + 1
      omega
    split
    · change width r.name + 1 + width (rows w fs rs).val.2 ≤ _
      omega
    · omega

private theorem block_width (w : ℕ) (fs : List Face) (raw : List (ℕ × ℕ))
    (b : Block) (g : List ℕ) (h : (runBlock w fs raw b).val = some g) :
    width g ≤ width b := by
  dsimp only [runBlock] at h
  split at h
  · injection h with hg
    rw [← hg]
    exact (rows_width w fs b.rows).trans (by change width b.rows ≤ width b.rows + width b.bridges + 1; omega)
  · contradiction

theorem written (w : ℕ) (fs : List Face) (raw : List (ℕ × ℕ)) (bs : List Block) :
    width (run w fs raw bs).val ≤ width bs + 1 := by
  induction bs with
  | nil => change 1 ≤ 1 + 1; decide
  | cons b bs ih =>
    cases h : (runBlock w fs raw b).val with
    | none =>
      simp only [run, h]
      change width (run w fs raw bs).val ≤ width b + 1 + width bs + 1
      omega
    | some g =>
      have bd:=block_width w fs raw b g h
      simp only [run, h]
      split <;> change _ ≤ width b + 1 + width bs + 1 <;> omega

end MostLikelyDelaunay.QueryOutput
