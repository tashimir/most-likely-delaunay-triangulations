-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.FieldCandidates

namespace MostLikelyDelaunay.EllipticField
open MeasureTheory CellTests FieldResponse BiasCalibration FieldGrid LocalDensityResponse

theorem calibrated {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (sym : MeasurePreserving (fun x : ℝ=>-x) μ μ)
    (g : LinearCycle ι) (d : ι) {J r G : ℝ} (window : Window (zeroLaw μ g d) J r G)
    (e : ℕ) (he : 2≤e) {S W : ℝ} (sp : 0<S) (wp : 0<W)
    (smallStart : 2*G*((dyadicStart e : ℝ)/S) < 7/5*W)
    (smallWeight : 7/5*W ≤ 11*J/6 * min (4*r/5) ((1/4)/S)) :
    ∃ k ≤ 4*e, 0<k ∧ field (dyadicStart e) k < 5/16 ∧
      (∀ i<k, field (dyadicStart e) i < 1/4 ∧ bias μ g d ((field (dyadicStart e) i : ℝ)/S)<7/5*W) ∧
      7/5*W ≤ bias μ g d ((field (dyadicStart e) k : ℝ)/S) ∧
      bias μ g d ((field (dyadicStart e) k : ℝ)/S)<21/10*W ∧
      bias μ g d ((field (dyadicStart e) k : ℝ)/S)<13/5*W := by
  classical
  let _ := atomless window
  let θ (i : ℕ) := (field (dyadicStart e) i : ℝ)/S
  have nonneg (i : ℕ) : 0≤θ i := by unfold θ field dyadicStart;push_cast;positivity
  have geom (i : ℕ) : θ (i+1) = 5*θ i/4 := by unfold θ field;push_cast;rw [pow_succ];ring
  have zero := bias_odd μ sym g d 0
  rw [neg_zero] at zero
  have bz : bias μ g d 0=0 := by linarith
  have lip := bias_lipschitz μ g d window (θ 0) 0
  rw [bz,sub_zero,sub_zero,abs_of_nonneg (nonneg 0)] at lip
  have initial : bias μ g d (θ 0) < 7/5*W :=
    ((le_abs_self _).trans lip).trans_lt (by simpa [θ,field] using smallStart)
  let z : ℝ := min (4*r/5) ((1/4)/S)
  have rad : 0<r := window.radius_pos
  have zpos : 0≤z := le_min (by linarith) (by positivity)
  have near := (near_bounds μ sym g d window zpos ((min_le_left _ _).trans (by linarith : 4*r/5≤r))).1
  have gain : 7/5*W≤bias μ g d z := smallWeight.trans near
  have mono := bias_monotone μ g d
  obtain ⟨K,cap,stop,earlier,bound⟩ := exists_dyadic_stop e he
  have final : 7/5*W≤bias μ g d (θ K) := by
    apply gain.trans (mono ((min_le_right _ _).trans ?_))
    apply (div_le_div_iff_of_pos_right sp).2
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr stop
  let existsK : ∃ i, 7/5*W≤bias μ g d (θ i) := ⟨K,final⟩
  let k := Nat.find existsK
  have hit : 7/5*W≤bias μ g d (θ k) := Nat.find_spec existsK
  have before (i : ℕ) (hi : i<k) : bias μ g d (θ i)<7/5*W := lt_of_not_ge (Nat.find_min existsK hi)
  have prior : k≤K := Nat.find_min' existsK final
  obtain ⟨i,hi⟩ : ∃ i, k=i+1 := by
    cases hk : k with
    | zero => rw [hk] at hit; exact False.elim ((not_lt_of_ge hit) initial)
    | succ i => exact ⟨i,rfl⟩
  have prev := before i (by omega)
  have startRange : θ i<z := lt_of_not_ge (fun big=>(not_lt_of_ge (gain.trans (mono big))) prev)
  have ratioBound := ratio μ sym g d window (nonneg i) (startRange.le.trans (min_le_left ..))
  rw [←geom,←hi] at ratioBound
  exact ⟨k,prior.trans cap,by omega,bound k prior,
    fun j hj=>⟨earlier j (hj.trans_le prior),before j hj⟩,hit,by linarith,by linarith⟩

end MostLikelyDelaunay.EllipticField
