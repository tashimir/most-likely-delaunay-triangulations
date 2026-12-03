-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Planar

namespace MostLikelyDelaunay.TypeMaximum
open Reduction Planar SampleSize FairCoins

noncomputable def types (n : ℕ) : Finset (Faces n) := by
  classical
  exact Finset.univ.filter Fallback.Valid

theorem mem_types {n : ℕ} (t : Faces n) : t∈types n ↔ Fallback.Valid t := by
  classical
  simp [types]

theorem nonempty_types (n : ℕ) : (types n).Nonempty :=
  ⟨Fallback.faces n,(mem_types _).2 (Fallback.valid_fallback n)⟩

noncomputable def optimum {n : ℕ} (p : Faces n→ℝ) : ℝ := (types n).sup' (nonempty_types n) p

theorem additive_success_probability {s : ℕ} (c : Centres s) (v : Columns s)
    {ε δ : ℚ} (he : 0<ε) (hd : 0<δ) (small : δ<1) :
    let p:=GaussianBins.probability (original c v)
    let bits:=draws ε δ*(SeedDim s*indexBits (s+1) ε)
    1-(δ:ℝ) ≤ (count (fun w : Tape bits=>optimum p-(ε:ℝ)≤p (output c v ε δ w)):ℝ)/2^bits := by
  let p:=GaussianBins.probability (original c v)
  obtain ⟨t,_,hit⟩:=(types (s+1)).exists_mem_eq_sup' (nonempty_types _) p
  change 1-(δ:ℝ) ≤ (count (fun w => optimum p-(ε:ℝ)≤p (output c v ε δ w)):ℝ)/_
  rw [show optimum p=p t from hit]
  have d : (0:ℝ)<δ := by exact_mod_cast hd
  exact (show 1-(δ:ℝ)≤1-(δ:ℝ)/2 by linarith).trans (additive c v he hd small t)

end MostLikelyDelaunay.TypeMaximum
