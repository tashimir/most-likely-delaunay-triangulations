-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.CountingGeneric

namespace MostLikelyDelaunay.CountingMode
open MeasureTheory Set RankTypes RankLaw CountingCandidates
open GaussianBoxes Reduction

def encodings : ℕ := 2^(121^2+3456)
noncomputable def constant : ℝ := max 1 ((encodings:ℝ)*countBase)
theorem constant_ge : 1≤constant := le_max_left ..

theorem lower {n : ℕ} (hn : 1≤n) :
    ∃ T : Faces n,1/((n.factorial:ℝ)*constant^n) ≤ prob T := by
  classical
  let μ := (law n).prod (law n)
  let S := candidates n
  obtain ⟨T,_,maximal⟩ := Finset.exists_max_image Finset.univ (@prob n) Finset.univ_nonempty
  have unionMass : μ.real (GridMass.window n)≤μ.real (⋃ F∈S,event F) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (CountingGeneric.inside n))
  have low := (GridMass.mass hn).trans (unionMass.trans (measureReal_biUnion_finset_le S event))
  have sum : (∑ F∈S,μ.real (event F))≤(S.card:ℝ)*prob T := by
    calc _ ≤ ∑ _∈S,prob T := Finset.sum_le_sum (fun F _ => maximal F (Finset.mem_univ _))
         _ = _ := by simp
  have count : (S.card:ℝ)≤(encodings:ℝ)^n := by exact_mod_cast card_bound hn
  have ne : 0≤prob T := ENNReal.toReal_nonneg
  have hp := (low.trans sum).trans (mul_le_mul_of_nonneg_right count ne)
  have pos : 0 < (n.factorial:ℝ)*countBase^n := mul_pos (by positivity) (pow_pos constant_pos _)
  have enpos : 0 < (encodings:ℝ) := by exact_mod_cast (pow_pos (by decide : 0<2) (121^2+3456))
  refine ⟨T,?_⟩
  have pc : 0 < (encodings:ℝ)*countBase := mul_pos enpos constant_pos
  have lc := pow_le_pow_left₀ pc.le (le_max_right 1 ((encodings:ℝ)*countBase)) n
  have nc : 0<constant := lt_of_lt_of_le zero_lt_one constant_ge
  apply (div_le_iff₀ (mul_pos (by positivity) (pow_pos nc n))).mpr
  have one := (div_le_iff₀ pos).mp hp
  have recast : 1≤prob T*((n.factorial:ℝ)*((encodings:ℝ)*countBase)^n) := by
    rw [mul_pow]
    convert one using 1;ring
  exact recast.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lc (by positivity)) ne)

end MostLikelyDelaunay.CountingMode
