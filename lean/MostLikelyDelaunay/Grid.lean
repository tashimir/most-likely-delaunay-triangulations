-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.TypeMaximum
import MostLikelyDelaunay.GenericInput

namespace MostLikelyDelaunay.Grid
open MeasureTheory ProbabilityTheory GridCurves Reduction Planar GaussianBins

noncomputable abbrev Law (s : ℕ) := Measure.pi (fun _ : Fin (SeedDim s) => gaussianReal 0 1)

def cell {s : ℕ} (c : Centres s) (v : Columns s) (q : ℕ) (j : Fin (SeedDim s) → Fin q) :=
  RationalOutput.classify (points c v (fun i => rep q (j i)))

theorem cell_correct {s q : ℕ} (c : Centres s) (v : Columns s) (j : Fin (SeedDim s) → Fin q) :
    cell c v q j = original c v (fun i => (rep q (j i) : ℝ)) := by
  rw [cell,RationalOutput.correct]
  congr 1
  funext i
  simp [points,realPoint,AffineInputs.locations]

theorem grid_error {s q : ℕ} (c : Centres s) (v : Columns s) (hq : 2 ≤ q)
    (E : Set (Option (Faces (s+1)))) :
    let bin := NormalBins.bin q (by omega)
    |(Law s).real (original c v ⁻¹' E) -
      (Law s).real {x | cell c v q (fun i => bin (x i)) ∈ E}| ≤ ((s+1:ℕ):ℝ)^4/q := by
  classical
  let : MeasurableSpace (Option (Faces (s+1))) := ⊤
  let : MeasurableSingletonClass (Option (Faces (s+1))) := ⟨fun _ => trivial⟩
  have pos : 0 < q := by omega
  let bin := NormalBins.bin q pos
  let repr := fun j : Fin q => (rep q j : ℝ)
  have inside (j : Fin q) : bin (repr j) = j := by
    obtain ⟨lo,hi⟩ := NormalSampler.in_bin hq j
    exact NormalBins.interior q pos j lo hi
  have hm : Measurable (original c v) := TypeClassifier.measurable.comp
    (AffineInputs.measurable (coords s) (fun i => realPoint (c i)) (fun i j => realPoint (v i j)))
  have err := QuantilePlane.output_bound (show SeedDim s = 2*(s+1) by unfold SeedDim; omega)
    (gaussianReal 0 1) (original c v) hm bin (NormalBins.mono q pos) repr inside
    ((measurable_of_finite _).comp (NormalBins.measurable q pos))
    (fun j => (NormalBins.uniform q pos j).le) (slices c v) E
  simpa only [cell_correct] using err

def digitCount (n : ℕ) := 2+4*Nat.clog 2 n
def exponent (n : ℕ) := 1+2*n*digitCount n
def low (n : ℕ) : ℚ := 1/(2:ℚ)^exponent n

theorem low_pos (n : ℕ) : 0 < low n := by unfold low; positivity

theorem low_le_one (n : ℕ) : low n ≤ 1 := by
  unfold low
  exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))

private theorem cells {n : ℕ} : 4*n^4 ≤ 2^digitCount n := by
  have cap := Nat.le_pow_clog (by decide : 1<2) n
  calc
    4*n^4 ≤ 4*(2^Nat.clog 2 n)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
    _ = _ := by rw [digitCount,pow_add,←pow_mul,Nat.mul_comm 4 (Nat.clog 2 n)]; rfl

theorem lower_optimum {s : ℕ} (c : Centres s) (v : Columns s)
    (h : ∀ j, GenericInputMap.det (realPoint (v j 0)) (realPoint (v j 1)) ≠ 0) :
    (low (s+1):ℝ) ≤ TypeMaximum.optimum (probability (original c v)) := by
  classical
  let : MeasurableSpace (Option (Faces (s+1))) := ⊤
  let : MeasurableSingletonClass (Option (Faces (s+1))) := ⟨fun _ => trivial⟩
  let n := s+1
  let q := 2^digitCount n
  have csize : 4*n^4 ≤ q := cells
  have hn : 1 ≤ n^4 := Nat.one_le_pow _ _ (by dsimp [n]; omega)
  have hq : 2 ≤ q := by omega
  let S := Finset.univ.image (cell c v q)
  let p := probability (original c v)
  let opt := TypeMaximum.optimum p
  have opt_nonneg : 0 ≤ opt := by
    obtain ⟨t,_,ht⟩ := (TypeMaximum.types n).exists_mem_eq_sup' (TypeMaximum.nonempty_types n) p
    change 0 ≤ (TypeMaximum.types n).sup' _ p
    rw [ht]
    exact measureReal_nonneg
  have full : {x : Fin (SeedDim s) → ℝ | cell c v q
      (fun i => NormalBins.bin q (by omega) (x i)) ∈ (S : Set _)} = Set.univ := by
    ext x
    simp [S]
  have err := grid_error c v hq (S:Set _)
  dsimp only at err
  rw [full] at err
  rw [show (Law s).real Set.univ = 1 by simp [measureReal_def]] at err
  have hr : ((n:ℝ)^4)/q ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<q)).2
    have bound : (4:ℝ)*n^4 ≤ q := by exact_mod_cast csize
    linarith
  have mass : (1:ℝ)/2 ≤ (Law s).real (original c v ⁻¹' (S:Set _)) := by
    have lowSide := (abs_le.mp (err.trans hr)).1
    linarith
  have hm : Measurable (original c v) := TypeClassifier.measurable.comp
    (AffineInputs.measurable (coords s) (fun i => realPoint (c i)) (fun i j => realPoint (v i j)))
  have term (out) (hout : out ∈ S) : (Law s).real (original c v ⁻¹' {out}) ≤ opt := by
    cases out with
    | none =>
      have nul := GenericInput.bottom_zero (coords s) (fun i => realPoint (c i))
        (fun i j => realPoint (v i j)) h
      change ((Law s) _).toReal ≤ opt
      rw [show (Law s) (original c v ⁻¹' {none})=0 from nul]
      simpa using opt_nonneg
    | some t =>
      obtain ⟨j,_,hit⟩ := Finset.mem_image.mp hout
      have valid := Fallback.valid_observed _ (by rw [←RationalOutput.correct]; exact hit)
      exact Finset.le_sup' p ((TypeMaximum.mem_types t).2 valid)
  have sumBound := Finset.sum_le_sum term
  rw [sum_measureReal_preimage_singleton S (fun y _ => hm (measurableSet_singleton y)),
    Finset.sum_const,nsmul_eq_mul] at sumBound
  have size : S.card ≤ q^(SeedDim s) := by
    simpa using Finset.card_image_le (f:=cell c v q) (s:=Finset.univ)
  have half := mass.trans (sumBound.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr size) opt_nonneg))
  have powers : 2^exponent n = 2*q^(SeedDim s) := by
    rw [exponent,pow_add,pow_one,show SeedDim s = 2*n by dsimp [n,SeedDim]; omega]
    dsimp [q]
    rw [←pow_mul,Nat.mul_comm (digitCount n)]
  change ((1/(2:ℚ)^exponent n:ℚ):ℝ) ≤ opt
  push_cast
  apply (div_le_iff₀ (by positivity)).2
  have powReal : (2:ℝ)^exponent n = 2*(q^(SeedDim s):ℕ) := by exact_mod_cast powers
  rw [powReal]
  linarith only [half,show opt*(2*(q^(SeedDim s):ℕ)) = 2*((q^(SeedDim s):ℕ)*opt) by ring]

end MostLikelyDelaunay.Grid
