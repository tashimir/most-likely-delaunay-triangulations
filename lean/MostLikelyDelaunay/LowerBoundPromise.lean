-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.Planar

namespace MostLikelyDelaunay.LowerBoundPromise
open SampleSize GaussianBins Planar FairCoins Reduction

private theorem same_tapes {b : ℕ} {A B : Tape b→Prop} {g : ℝ}
    (bound : g≤(count A:ℝ)/(2:ℝ)^b) (h : ∀ w,A w→B w) :
    g≤(count B:ℝ)/(2:ℝ)^b :=
  bound.trans (div_le_div_of_nonneg_right (by exact_mod_cast count_mono h) (by positivity))

theorem relative {s : ℕ} (c : Centres s) (v : Columns s) (target : Faces (s+1))
    {η low δ : ℚ} (hη : 0<η) (hlo : 0<low) (hd : 0<δ) (small : δ<1)
    (lower : (low:ℝ)≤probability (original c v) target) :
    let p:=probability (original c v)
    let eps:=η*low
    let bits:=draws eps δ*(SeedDim s*indexBits (s+1) eps)
    1-(δ:ℝ)/2≤(count (fun w : Tape bits=>(1-(η:ℝ))*p target≤p (output c v eps δ w)):ℝ)/2^bits := by
  dsimp only
  apply same_tapes (additive c v (mul_pos hη hlo) hd small target)
  intro w h
  push_cast at h
  have ηpos : (0:ℝ)≤η := by exact_mod_cast hη.le
  linarith only [h,mul_le_mul_of_nonneg_left lower ηpos]

theorem recover {s : ℕ} (c : Centres s) (v : Columns s) (target : Faces (s+1))
    {low γ δ : ℚ} (hlo : 0<low) (hg : 0<γ) (hd : 0<δ) (small : δ<1)
    (lower : (low:ℝ)≤probability (original c v) target)
    (gap : ∀ t,Fallback.Valid t → t≠target →
      probability (original c v) t≤(1-(γ:ℝ))*probability (original c v) target) :
    let eps:=low*γ/2
    let bits:=draws eps δ*(SeedDim s*indexBits (s+1) eps)
    1-(δ:ℝ)/2≤(count (fun w : Tape bits=>output c v eps δ w=target):ℝ)/2^bits := by
  dsimp only
  apply same_tapes (additive c v (div_pos (mul_pos hlo hg) (by norm_num : (0:ℚ)<2)) hd small target)
  intro w h
  by_contra ne
  have loss:=gap _ (valid c v _ _ w) ne
  push_cast at h
  have a : (0:ℝ)<low := by exact_mod_cast hlo
  have b : (0:ℝ)<γ := by exact_mod_cast hg
  nlinarith only [h,loss,mul_le_mul_of_nonneg_left lower b.le,mul_pos a b]

end MostLikelyDelaunay.LowerBoundPromise
