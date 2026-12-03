-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GeomSize
import MostLikelyDelaunay.SingleSchedule

set_option maxHeartbeats 2000000

namespace MostLikelyDelaunay.ProbSchedule
open MeasureTheory GridEdgeListProducer GridSparseLabels SingleConstruction Probability
open GeometryLabels GeomTemplate GeomTable
open scoped InnerProductSpace

def tolerance {raw : List Arc} (F : SingleSchedule.Constants) (A : Template raw) (code : ℕ) (c : ℚ) :=
  let M:=GeomSize.count A code
  c/(16*F.density*M*2^M)

def index (F : SingleSchedule.Constants) (raw : List Arc) (code : ℕ) :=
  StabilityTuning.index F.tailC F.tailPower (SingleSchedule.beta F raw) (sites raw code).length

noncomputable def exceptional {raw : List Arc} {cap : ℕ} (A : Template raw)
    (τ σ : ℚ) (cent : Label (sites raw cap)→GridCurves.Point) : Set (Label (sites raw cap)→ℂ) :=
  {x | ∃ b q, |GeometryFieldSigns.score A.contacts (@t cap) u field (label A) b x q|≤(τ:ℝ)} ∪
  {x | ¬StabilityFaces.NoCollinear (Mode.design cent σ x)}

attribute [local irreducible] SingleSchedule.bound
  SingleSchedule.beta SingleSchedule.large Probability.cycle Probability.marked

theorem reps_pos {r : ℕ} {c : ℚ} {β : ℝ} (hc : 0<c) (hc1 : c≤1)
    (reps : Real.log (1/(c:ℝ))+4≤(r:ℝ)*β) : 0<r := by
  by_contra! z
  have zr : r=0 := by omega
  have cpos : 0<(c:ℝ):=by exact_mod_cast hc
  have cle : (c:ℝ)≤1:=by exact_mod_cast hc1
  have lg:=Real.log_nonneg (show 1≤1/(c:ℝ) from (le_div_iff₀ cpos).2 (by simpa only [one_mul] using cle))
  rw [zr,Nat.cast_zero,zero_mul] at reps
  linarith

theorem suitable {raw : List Arc} (A : Template raw) {cap r : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b : CandidateTemplate.Block cap) {β : ℚ} (good : Suitable.CertifiedBlock A μ b β) :
    ∃ K : Finset (Block (key cap r)), K.card=r ∧ ∀ a∈K,
      CandidateDecoding.Certified μ (GridForest.graph (encoded raw)) (cycle A.D (t a)) (marked A.D A.contacts)
        (bridges A.D A.contacts (u a)) (field a) β := by
  let embedding : Fin r ↪ Block (key cap r):=⟨fun i=>copyIdx cap r i b,copy_injective cap r b⟩
  refine ⟨Finset.univ.map embedding,by simp,?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp ha
  obtain ⟨ct,cu,cf⟩:=copy_params cap r i b
  change CandidateDecoding.Certified μ _ (cycle A.D (t (copyIdx cap r i b))) _
    (bridges A.D A.contacts (u (copyIdx cap r i b))) (field (copyIdx cap r i b)) _
  rw [ct,cu,cf]
  exact good

theorem budgets {raw : List Arc} (A : Template raw) (F : SingleSchedule.Constants) (code : ℕ)
    (c : ℚ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : SingleSchedule.Valid F ν μ) (law : ∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z=>inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν≪volume)
    (v : Fin (names raw).length) (b : Block code) (hb : 0<SingleSchedule.beta F raw)
    (clip : SingleSchedule.beta F raw≤1/2) (hc : 0<c) (hc1 : c≤1) :
    let τ:=tolerance F A code c
    let s:=index F raw code
    0<τ ∧ τ≤1 ∧
      64*(Fintype.card (Label (sites raw code)):ℝ)*ν.real (SingleSchedule.large s)≤1 ∧
      ∀ cent : Label (sites raw code)→GridCurves.Point,∀ σ : ℚ,0<σ →
      (Measure.pi (fun _ : Label (sites raw code)=>ν)).real (exceptional A τ σ cent)≤(c:ℝ)/(8*2^GeomSize.count A code) := by
  classical
  intro τ s
  let q : Cells A.D:=.inl ⟨v,marked A.D A.contacts v⟩
  have hi : 0<Fintype.card (Label (sites raw code)) := Fintype.card_pos_iff.mpr ⟨(chart A b q).vertex 0⟩
  have hM : 0<Fintype.card (Σ _ : Block code,Cells A.D) := Fintype.card_pos_iff.mpr ⟨⟨b,q⟩⟩
  have each (z : Block code) : Function.Injective (label A z) := by
    intro p q e
    have h : (⟨z,p⟩ : Σ _ : Block code,Slots A.D)=⟨z,q⟩ := distinct A code e
    exact congrArg Sigma.snd h
  have projected:=ExceptionalEvents.budgets (I:=Label (sites raw code)) (B:=Block code) (D:=A.D)
    (G:=F.density) (β:=c) A.contacts ν μ law V.density_pos V.dominates tail ac
    (@t code) (@u code) (fun z=>(field (cap:=code) z:ℝ)) (label A (cap:=code)) each hi hM hc
  have g : (1:ℚ)≤F.density := by exact_mod_cast V.density_pos
  have m : (1:ℚ)≤GeomSize.count A code := by exact_mod_cast hM
  have den : (1:ℚ)≤16*F.density*GeomSize.count A code*2^GeomSize.count A code := by
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ (by norm_num))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) g) m
  have clipT : τ≤1 := (div_le_one (zero_lt_one.trans_le den)).2 (hc1.trans den)
  have npos : 0<(sites raw code).length := by simpa only [Fintype.card_fin] using hi
  have cutoff:=StabilityTuning.index_spec ν norm F.tailC V.tail_pos hb _ npos V.tailBound
  refine ⟨projected.1,clipT,?_ ,?_⟩
  · have a : 256*(Fintype.card (Label (sites raw code)):ℝ)*ν.real (SingleSchedule.large s)≤(SingleSchedule.beta F raw:ℝ):=by
      simpa only [SingleSchedule.large,s,index,Fintype.card_fin] using cutoff.2.1
    have z : (SingleSchedule.beta F raw:ℝ)≤1/2:= by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 clip
    linarith only [a,z]
  · intro cent σ hs
    exact projected.2.choose_spec.2.2 (fun i=>GridCurves.realPoint (cent i)) (by exact_mod_cast hs.ne' : (σ:ℝ)≠0)

end MostLikelyDelaunay.ProbSchedule
