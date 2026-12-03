-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.LocalFaces
import MostLikelyDelaunay.GenericCentres
import MostLikelyDelaunay.FaceTransfer

namespace MostLikelyDelaunay.UnitScale
open IncirclePolynomial LocalCircumdisk LocalFaces MeasureTheory

noncomputable def scale (s : ℝ) (p : Point) : Point := (s*p.1,s*p.2)

theorem distance (s : ℝ) (p q : Point) :
    sqdist (scale s p) (scale s q)=s^2*sqdist p q := by
  simp only [sqdist,normSq,scale,Prod.fst_sub,Prod.snd_sub]; ring

theorem faces [DecidableEq I] {s : ℝ} (pos : 0<s) (p : I→Point) (S : Finset I) :
    labelledTriangles (fun i => scale s (p i)) S=labelledTriangles p S := by
  classical
  ext F
  simp only [labelledTriangles,Finset.mem_filter]
  congr! 2
  constructor
  · rintro ⟨z,R,eq,ge⟩
    let q : Point := (z.1/s,z.2/s)
    have back : scale s q=z := by
      apply Prod.ext <;> dsimp [scale,q] <;> field_simp
    refine ⟨q,R/s^2,fun i hi => ?_,fun i hi => ?_⟩
    · apply (eq_div_iff (pow_ne_zero 2 pos.ne')).2
      simpa only [←back,distance,mul_comm] using eq i hi
    · apply (div_le_iff₀ (sq_pos_of_pos pos)).2
      simpa only [←back,distance,mul_comm] using ge i hi
  · rintro ⟨z,R,eq,ge⟩
    refine ⟨scale s z,s^2*R,fun i hi => ?_,fun i hi => ?_⟩
    · rw [distance,eq i hi]
    · rw [distance]; exact mul_le_mul_of_nonneg_left (ge i hi) (sq_nonneg s)

theorem unit_faces [Fintype I] [DecidableEq I] {σ : ℚ} (hs : 0<σ)
    (y : I → GridCurves.Point) (Z : I→Point) :
    labelledTriangles (fun i => ((y i).1/σ+ (Z i).1, (y i).2/σ+ (Z i).2)) Finset.univ =
    labelledTriangles (fun i => ((y i).1+(σ:ℝ)*(Z i).1,(y i).2+(σ:ℝ)*(Z i).2)) Finset.univ := by
  have pos : (0:ℝ)<σ := by exact_mod_cast hs
  rw [←faces pos (fun i => (((y i).1:ℝ)/σ+ (Z i).1,((y i).2:ℝ)/σ+(Z i).2)) Finset.univ]
  congr 1
  funext i
  apply Prod.ext <;> dsimp [scale] <;> field_simp

variable {Ω : Type*} [MeasurableSpace Ω]

def IsMode (μ : Measure Ω) (read : Ω→Y) (t : Y) :=
  ∀ u, μ.real (read ⁻¹' {u}) ≤ μ.real (read ⁻¹' {t})

theorem transport {μ : Measure Ω} {read next : Ω→Y} (e : ∀ z,read z=next z) (t : Y) :
    IsMode μ read t ↔ IsMode μ next t := by rw [funext e]

end MostLikelyDelaunay.UnitScale
