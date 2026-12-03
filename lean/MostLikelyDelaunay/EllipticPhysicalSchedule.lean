-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticPhysicalException
import MostLikelyDelaunay.EllipticLaw
import MostLikelyDelaunay.ProbSchedule

set_option maxHeartbeats 2000000
namespace MostLikelyDelaunay.EllipticPhysicalSchedule
open MeasureTheory GridEdgeListProducer GridSparseLabels SingleConstruction Probability
open GeometryLabels GeomTemplate GeomTable ProbSchedule
open EllipticPhysical (markScale)
open EllipticLayout EllipticPhysicalLaw

attribute [local irreducible] SingleSchedule.bound SingleSchedule.beta SingleSchedule.large
  Probability.cycle Probability.marked

theorem suitable (M : ℂ ≃L[ℝ] ℂ) {raw : List Arc} (A : Template raw) {cap r : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b : CandidateTemplate.Block cap) {β : ℚ} (good : EllipticBlocks.BlockCert M A μ b β) :
    ∃ K : Finset (Block (key cap r)), K.card=r ∧ ∀ a∈K,
      CandidateDecoding.Certified μ (GridForest.graph (encoded raw)) (cycleData M A.D (t a)) (marked A.D A.contacts)
        (bridgeData M A.D A.contacts (u a)) ((field a:ℝ)/markScale M (t a)) β := by
  let embedding : Fin r ↪ Block (key cap r):=⟨fun i=>copyIdx cap r i b,copy_injective cap r b⟩
  refine ⟨Finset.univ.map embedding,by simp,?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp ha
  obtain ⟨ct,cu,cf⟩:=copy_params cap r i b
  change CandidateDecoding.Certified μ _ (cycleData M A.D (t (copyIdx cap r i b))) _
    (bridgeData M A.D A.contacts (u (copyIdx cap r i b))) ((field (copyIdx cap r i b):ℝ)/markScale M (t (copyIdx cap r i b))) _
  rw [ct,cu,cf]
  exact good

theorem budgets {raw : List Arc} (A : Template raw) (F : SingleSchedule.Constants) (code : ℕ)
    (c : ℚ) (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : EllipticLaw.Valid F M ν μ) (law : ∀ w : ℂ,‖w‖=1 → ν.map (fun z=>inner ℝ w z)=μ)
    (v : Fin (names raw).length) (b : Block code) (hb : 0<SingleSchedule.beta F raw)
    (clip : SingleSchedule.beta F raw≤1/2) (hc : 0<c) (hc1 : c≤1) :
    let τ:=tolerance F A code c
    let s:=index F raw code
    0<τ ∧ τ≤1 ∧
      64*(Fintype.card (Label (sites raw code)):ℝ)*(ν.map M).real (SingleSchedule.large s)≤1 ∧
      ∀ cent : Label (sites raw code)→GridCurves.Point,∀ σ : ℚ,0<σ →
      (Measure.pi (fun _ : Label (sites raw code)=>ν.map M)).real (exceptional A τ σ cent)≤(c:ℝ)/(8*2^GeomSize.count A code) := by
  classical
  intro τ s
  let q : Cells A.D:=.inl ⟨v,marked A.D A.contacts v⟩
  have hi : 0<Fintype.card (Label (sites raw code)) := Fintype.card_pos_iff.mpr ⟨(chart A b q).vertex 0⟩
  have hM : 0<Fintype.card (Σ _ : Block code,Cells A.D) := Fintype.card_pos_iff.mpr ⟨⟨b,q⟩⟩
  have each (z : Block code) : Function.Injective (label A z) := by
    intro p q e
    have h : (⟨z,p⟩ : Σ _ : Block code,Slots A.D)=⟨z,q⟩ := distinct A code e
    exact congrArg Sigma.snd h
  obtain ⟨g₀,hg,dom,price⟩:=V.scalar_bound
  have ht : 0<τ := by
    have gc : (0:ℚ)<F.density := Nat.cast_pos.mpr V.density_pos
    have mc : (0:ℚ)<GeomSize.count A code := Nat.cast_pos.mpr hM
    exact div_pos hc (mul_pos (mul_pos (mul_pos (by decide : (0:ℚ)<16) gc) mc) (pow_pos (by decide : (0:ℚ)<2) _))
  have g : (1:ℚ)≤F.density := by exact_mod_cast V.density_pos
  have m : (1:ℚ)≤GeomSize.count A code := by exact_mod_cast hM
  have den : (1:ℚ)≤16*F.density*GeomSize.count A code*2^GeomSize.count A code := by
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ (by norm_num))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) g) m
  have clipT : τ≤1 := (div_le_one (zero_lt_one.trans_le den)).2 (hc1.trans den)
  have npos : 0<(sites raw code).length := by simpa only [Fintype.card_fin] using hi
  have cutoff:=StabilityTuning.index_spec (ν.map M) norm F.tailC V.tail_pos hb _ npos V.tailBound
  refine ⟨ht,clipT,?_ ,?_⟩
  · have a : 256*(Fintype.card (Label (sites raw code)):ℝ)*(ν.map M).real (SingleSchedule.large s)≤(SingleSchedule.beta F raw:ℝ):=by
      simpa only [SingleSchedule.large,s,ProbSchedule.index,Fintype.card_fin] using cutoff.2.1
    have z : (SingleSchedule.beta F raw:ℝ)≤1/2:= by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 clip
    linarith only [a,z]
  · intro cent σ hs
    have actual := EllipticPhysicalException.exceptional A.contacts M ν μ law hg dom price V.strips
      (@t code) u (fun z=>(field z:ℝ)) (label A) each (by exact_mod_cast ht.le : 0≤(τ:ℝ))
      (fun i=>GridCurves.realPoint (cent i)) (by exact_mod_cast hs.ne' : (σ:ℝ)≠0)
    apply actual.trans
    have tol : (τ:ℝ)=GeometricPrecision.tolerance (c:ℝ) F.density (GeomSize.count A code) := by
      simp [τ,tolerance,GeometricPrecision.tolerance]
    rw [tol]
    exact (GeometricPrecision.tolerance_budget _ hM (by exact_mod_cast V.density_pos)
      (by exact_mod_cast hc.le) (P:=1/(2:ℝ)^GeomSize.count A code) le_rfl).1.le

end MostLikelyDelaunay.EllipticPhysicalSchedule
