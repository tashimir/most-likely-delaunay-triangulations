-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.GeometricLaw

namespace MostLikelyDelaunay.QuantileLemma
open MeasureTheory ProbabilityTheory Set Planar GridCurves Reduction
open NormalCDF NormalBins

def cell (q : ℕ) (j : Fin q) : Set ℝ := {x | bin q j.pos x = j}

theorem phi_lt_one (x : ℝ) : phi x < 1 :=
  (strict_phi (lt_add_one x)).trans_le measureReal_le_one

theorem mem_cell {q : ℕ} (j : Fin q) (x : ℝ) :
    x ∈ cell q j ↔ (j:ℝ)/q ≤ phi x ∧ phi x < ((j:ℝ)+1)/q := by
  have qpos : (0:ℝ) < q := by exact_mod_cast j.pos
  have p0 : 0 ≤ phi x := measureReal_nonneg
  have nn : 0 ≤ (q:ℝ)*phi x := mul_nonneg qpos.le p0
  rw [div_le_iff₀ qpos, lt_div_iff₀ qpos]
  change bin q j.pos x = j ↔ _
  rw [Fin.ext_iff]
  change min ⌊(q:ℝ)*phi x⌋₊ (q-1) = j.val ↔ _
  constructor
  · intro h
    have hj : j.val ≤ ⌊(q:ℝ)*phi x⌋₊ := by rw [← h]; exact min_le_left _ _
    have low : (j.val:ℝ) ≤ (q:ℝ)*phi x :=
      (show (j.val:ℝ) ≤ ⌊(q:ℝ)*phi x⌋₊ by exact_mod_cast hj).trans (Nat.floor_le nn)
    refine ⟨by linarith, ?_⟩
    rcases le_total ⌊(q:ℝ)*phi x⌋₊ (q-1) with hle | hge
    · rw [min_eq_left hle] at h
      have up := Nat.lt_floor_add_one ((q:ℝ)*phi x)
      rw [h] at up
      linarith
    · rw [min_eq_right hge] at h
      have last : (j.val:ℝ)+1 = q := by
        have : j.val+1 = q := by have := j.pos; omega
        exact_mod_cast this
      have one := phi_lt_one x
      nlinarith
  · rintro ⟨lo, hi⟩
    have fl : ⌊(q:ℝ)*phi x⌋₊ = j.val := by
      rw [Nat.floor_eq_iff nn]
      constructor <;> linarith
    rw [fl, min_eq_left (by have := j.isLt; omega)]

theorem cell_prob {q : ℕ} (j : Fin q) : (gaussianReal 0 1).real (cell q j) = 1/(q:ℝ) :=
  uniform q j.pos j

theorem cell_ordConnected {q : ℕ} (j : Fin q) : (cell q j).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  have a := mono q j.pos hz.1
  have b := mono q j.pos hz.2
  change bin q j.pos x = j at hx
  change bin q j.pos y = j at hy
  rw [hx] at a
  rw [hy] at b
  exact le_antisymm b a

theorem cell_lt {q : ℕ} {j k : Fin q} (h : j < k) {x y : ℝ} (hx : x ∈ cell q j)
    (hy : y ∈ cell q k) : x < y := by
  by_contra hyx
  have m := mono q j.pos (not_lt.mp hyx)
  change bin q j.pos x = j at hx
  change bin q j.pos y = k at hy
  rw [hx, hy] at m
  exact absurd h (not_lt.mpr m)

theorem self_mem {q : ℕ} (hq : 0 < q) (x : ℝ) : x ∈ cell q (bin q hq x) := rfl

theorem interior_cell {q : ℕ} (j : Fin q) :
    interior (cell q j) = {x | (j:ℝ)/q < phi x ∧ phi x < ((j:ℝ)+1)/q} := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨ε, hε, ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have l : x-ε/2 ∈ cell q j :=
      ball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have r : x+ε/2 ∈ cell q j :=
      ball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [mem_cell] at l r
    exact ⟨l.1.trans_lt (strict_phi (by linarith)), (strict_phi (by linarith)).trans r.2⟩
  · apply interior_maximal
    · intro x hx
      exact (mem_cell j x).mpr ⟨hx.1.le, hx.2⟩
    · exact (isOpen_lt continuous_const continuous_phi).inter
        (isOpen_lt continuous_phi continuous_const)

theorem coupling_mem {s q : ℕ} (c : Centres s) (v : Columns s) (hq : 2 ≤ q) (rep : Fin q → ℚ)
    (inside : ∀ j, (rep j : ℝ) ∈ cell q j) (E : Set (Option (Faces (s+1)))) :
    let ρ := Measure.pi (fun _ : Fin (SeedDim s) => gaussianReal 0 1)
    |ρ.real ((original c v) ⁻¹' E) -
      ρ.real {x | original c v (fun i => (rep (bin q (by omega) (x i)) : ℝ)) ∈ E}| ≤
      ((s+1:ℕ):ℝ)^4/q := by
  let : MeasurableSpace (Option (Faces (s+1))) := ⊤
  let : MeasurableSingletonClass (Option (Faces (s+1))) := ⟨fun _ => trivial⟩
  have pos : 0 < q := by omega
  have meas : Measurable (original c v) := TypeClassifier.measurable.comp
    (AffineInputs.measurable (coords s) (fun i => realPoint (c i)) (fun i j => realPoint (v i j)))
  exact QuantilePlane.output_bound (d:=2*s+1) (n:=s+1) (by omega) (gaussianReal 0 1)
    (original c v) meas (bin q pos) (mono q pos) (fun j => (rep j : ℝ)) (fun j => inside j)
    ((measurable_of_finite _).comp (NormalBins.measurable q pos))
    (fun j => (uniform q pos j).le) (slices c v) E

theorem coupling {s q : ℕ} (c : Centres s) (v : Columns s) (hq : 2 ≤ q) (rep : Fin q → ℚ)
    (inside : ∀ j, (rep j : ℝ) ∈ interior (cell q j)) (E : Set (Option (Faces (s+1)))) :
    let ρ := Measure.pi (fun _ : Fin (SeedDim s) => gaussianReal 0 1)
    |ρ.real ((original c v) ⁻¹' E) -
      ρ.real {x | original c v (fun i => (rep (bin q (by omega) (x i)) : ℝ)) ∈ E}| ≤
      ((s+1:ℕ):ℝ)^4/q :=
  coupling_mem c v hq rep (fun j => interior_subset (inside j)) E

end MostLikelyDelaunay.QuantileLemma
