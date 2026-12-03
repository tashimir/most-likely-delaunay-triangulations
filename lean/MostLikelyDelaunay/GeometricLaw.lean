-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.Planar
import MostLikelyDelaunay.GenericInput

namespace MostLikelyDelaunay.GeometricLaw
open MeasureTheory ProbabilityTheory Planar GridCurves Reduction

theorem zero_degeneracy {s : ℕ} (c : Centres s) (v : Columns s)
    (invertible : ∀ j,(v j 0).1*(v j 1).2-(v j 0).2*(v j 1).1 ≠ 0) :
    (Measure.pi (fun _ : Fin (SeedDim s)=>gaussianReal 0 1)) {x | original c v x=none}=0 := by
  apply GenericInput.bottom_zero
  intro j
  simpa only [GenericInputMap.det,realPoint,←Rat.cast_mul,←Rat.cast_sub,Rat.cast_ne_zero] using invertible j

theorem quantile_bound {s q : ℕ} (c : Centres s) (v : Columns s) (hq : 2≤q)
    (E : Set (Option (Faces (s+1)))) :
    let μ:=gaussianReal 0 1
    let ρ:=Measure.pi (fun _ : Fin (SeedDim s)=>μ)
    let r (x : ℝ):ℝ:=GaussianBins.rep q (NormalBins.bin q (by omega) x)
    |ρ.real ((original c v) ⁻¹' E)-ρ.real {x|original c v (fun i=>r (x i))∈E}| ≤
      ((s+1:ℕ):ℝ)^4/q := by
  let : MeasurableSpace (Option (Faces (s+1))) := ⊤
  let : MeasurableSingletonClass (Option (Faces (s+1))) := ⟨fun _=>trivial⟩
  have pos : 0<q:=by omega
  have meas : Measurable (original c v) := TypeClassifier.measurable.comp
    (AffineInputs.measurable (coords s) (fun i=>realPoint (c i)) (fun i j=>realPoint (v i j)))
  have inside (j : Fin q) := NormalSampler.in_bin hq j
  exact QuantilePlane.output_bound (d:=2*s+1) (n:=s+1) (by omega) (gaussianReal 0 1)
    (original c v) meas (NormalBins.bin q pos) (NormalBins.mono q pos)
    (fun j=>(GaussianBins.rep q j:ℝ)) (fun j=>NormalBins.interior q pos j (inside j).1 (inside j).2)
    ((measurable_of_finite _).comp (NormalBins.measurable q pos))
    (fun j=>(NormalBins.uniform q pos j).le) (slices c v) E

end MostLikelyDelaunay.GeometricLaw
