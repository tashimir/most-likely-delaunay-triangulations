-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.QuantileMachine
import MostLikelyDelaunay.QuantileLemma

namespace MostLikelyDelaunay.QuantileCouplingLemma
open MeasureTheory ProbabilityTheory Set Planar Reduction
open WordMachine TMCall LayoutCode BinaryOps NormalBins
open QuantileLemma (cell interior_cell coupling)
open QuantileMachine (rep)

theorem rep_interior {q : ℕ} (hq : 2 ≤ q) (j : Fin q) : (rep q j : ℝ) ∈ interior (cell q j) := by
  rw [interior_cell]
  exact QuantileMachine.rep_inside hq j

theorem quantile_coupling :
    (∀ {s q : ℕ} (c : Centres s) (v : Columns s) (hq : 2 ≤ q) (r : Fin q → ℚ),
      (∀ j, (r j : ℝ) ∈ interior (cell q j)) → ∀ E : Set (Option (Faces (s+1))),
      let ρ := Measure.pi (fun _ : Fin (SeedDim s) => gaussianReal 0 1)
      |ρ.real ((original c v) ⁻¹' E) -
        ρ.real {x | original c v (fun i => (r (bin q (by omega) (x i)) : ℝ)) ∈ E}| ≤
        ((s+1:ℕ):ℝ)^4/q) ∧
    (∃ (R : Routine) (C d : ℕ), ∀ q j : ℕ, 2 ≤ q → (hj : j < q) →
      GridTheorem.Halted R (enc (N.mk q, N.mk j)) (C*(q.size+1)^d) (enc (rep q j)) ∧
      (rep q j : ℝ) ∈ interior (cell q ⟨j, hj⟩) ∧
      (rep q j).num.natAbs.size ≤ 3*q.size+8 ∧ (rep q j).den.size ≤ 2*q.size+7) := by
  refine ⟨fun c v hq r inside E => coupling c v hq r inside E, ?_⟩
  obtain ⟨R, C, d, h⟩ := QuantileMachine.generation
  refine ⟨R, C, d, fun q j hq hj => ?_⟩
  obtain ⟨run, -, -, num, den, -⟩ := h q j hq hj
  exact ⟨run, rep_interior hq ⟨j, hj⟩, num, den⟩

theorem machine_coupling {s q : ℕ} (c : Centres s) (v : Columns s) (hq : 2 ≤ q)
    (E : Set (Option (Faces (s+1)))) :
    let ρ := Measure.pi (fun _ : Fin (SeedDim s) => gaussianReal 0 1)
    |ρ.real ((original c v) ⁻¹' E) -
      ρ.real {x | original c v (fun i => (rep q (bin q (by omega) (x i)) : ℝ)) ∈ E}| ≤
      ((s+1:ℕ):ℝ)^4/q :=
  coupling c v hq (fun j => rep q j) (fun j => rep_interior hq j) E

end MostLikelyDelaunay.QuantileCouplingLemma
