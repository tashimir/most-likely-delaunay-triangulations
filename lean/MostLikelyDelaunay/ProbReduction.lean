-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ProbSchedule
import MostLikelyDelaunay.RepeatedStableGlue
import MostLikelyDelaunay.ProbMode
import MostLikelyDelaunay.Reduction
set_option maxHeartbeats 1600000

namespace MostLikelyDelaunay.ProbReduction
open MeasureTheory IncirclePolynomial GeometryLabels GeomTemplate GeomTable Reduction ProbMode
open GridEdgeListProducer GridSparseLabels SingleConstruction Probability SingleSchedule
open scoped InnerProductSpace

noncomputable def decode {raw : List Arc} (A : Template raw) (cap : ℕ) :=
  Mode.answer raw (List.finRange (table cap).length) A.contacts (fun b q=>(chart A b q).vertex)

noncomputable local instance (L : Set ℂ) (x : I→ℂ) : DecidablePred (fun i => x i∉L) := Classical.decPred _

theorem assemble {raw : List Arc} (A : Template raw) (F : Constants) (r : ℕ) (c : ℚ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : Valid F ν μ)
    (law : ∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z=>inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν≪volume)
    (deg : Degree raw) (sim : Simple raw) (v : Fin (names raw).length)
    (hc : 0<c) (hc1 : c≤1) (reps : Real.log (1/(c:ℝ))+4≤(r:ℝ)*(beta F raw:ℝ))
    (σ : ℚ) (positive : 0<σ)
    (cent : Label (sites raw (key (SingleSchedule.bound F raw) r))→GridCurves.Point)
    (keep : ∀ x ∉ ProbSchedule.exceptional A (ProbSchedule.tolerance F A (key (SingleSchedule.bound F raw) r) c) σ cent,
      let S:=Finset.univ.filter (fun i => x i∉large (ProbSchedule.index F raw (key (SingleSchedule.bound F raw) r)))
      StabilityFaces.Preserves (fun i:S=>GridCurves.realPoint ((sites raw (key (SingleSchedule.bound F raw) r)).get i.val))
        (fun i:S=>Mode.design cent σ x i.val))
    (metric : ∀ x,∀ b : Block (key (SingleSchedule.bound F raw) r),∀ q : Cells A.D,
      (∀ i,‖x ((chart A b q).vertex i)‖≤(2:ℝ)^ProbSchedule.index F raw (key (SingleSchedule.bound F raw) r)) →
      ∃ h : ℝ, h≤1/800 ∧ h≤((cell A b q).t:ℝ)/800 ∧ ∀ j,
      LocalCircumdisk.radius (Mode.design cent σ x ((chart A b q).vertex j)-GridCurves.realPoint (site (cell A b q) j))≤h)
    (tested : ∀ x : Label (sites raw (key (SingleSchedule.bound F raw) r))→ℂ,∀ b : Block (key (SingleSchedule.bound F raw) r),∀ q : Cells A.D,
      (∀ i,‖x ((chart A b q).vertex i)‖≤(2:ℝ)^ProbSchedule.index F raw (key (SingleSchedule.bound F raw) r)) →
      (ProbSchedule.tolerance F A (key (SingleSchedule.bound F raw) r) c:ℝ) < |GeometryFieldSigns.score A.contacts t u field (label A) b x q| →
      let p:=Mode.design cent σ x
      let l:=(chart A b q).vertex
      let Δ:=incircle (p (l 0)) (p (l 1)) (p (l 2)) (p (l 3))
      Δ≠0 ∧ Mode.linear A.contacts t u (fun b => (field b:ℝ)) (label A) b x q =
        decide (0< -GeometryArea.hand (cell A b q)*Δ)) :
    ∀ mode,Qualified (Measure.pi (fun _ : Label (sites raw (key (SingleSchedule.bound F raw) r))=>ν)) (c:ℝ) (observed (fun i => GenericCentres.rescale σ (cent i))) mode → Original.maximum raw (ProbReduction.decode A (key (SingleSchedule.bound F raw) r) mode) := by
  classical
  let cap:=key (SingleSchedule.bound F raw) r
  let N:=ProbSchedule.exceptional A (ProbSchedule.tolerance F A (key (SingleSchedule.bound F raw) r) c) σ cent
  let s:=ProbSchedule.index F raw (key (SingleSchedule.bound F raw) r)
  obtain ⟨hb,clip,b,good⟩:=V.block raw A deg sim v
  have rp:=ProbSchedule.reps_pos hc hc1 reps
  let b₀:=copyIdx (SingleSchedule.bound F raw) r ⟨0,rp⟩ b
  obtain ⟨_,_,confine,rare⟩:=ProbSchedule.budgets A F cap c ν μ V law tail ac v b₀ hb clip hc hc1
  obtain ⟨K,card,cert⟩:=ProbSchedule.suitable (r:=r) A μ b good
  have generic (x) (hx : x∉N) : StabilityFaces.NoCollinear (Mode.design cent σ x) :=
    by_contra fun bad => hx (.inr bad)
  have small (x : Label (sites raw cap)→ℂ) (b : Block cap) (q : Cells A.D)
      (ok : ∀ i∈CellReading.support (chart A) b q,x i∉large s) (i : Fin 4) : ‖x ((chart A b q).vertex i)‖≤(2:ℝ)^s :=
    le_of_not_gt (ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have test (x) (hn : x∉N) (d : Block cap) (q : Cells A.D) (ok : ∀ i∈CellReading.support (chart A) d q,x i∉large s) :=
    tested x d q (small x d q ok) (lt_of_not_ge fun near => hn (.inl ⟨d,q,near⟩))
  have res:=ProbMode.every_qualified sim A.contacts (List.finRange (table cap).length) (sites raw cap)
    (cell A) (chart A) (valid_cell A) (injective A cap) (separation A cap) ν μ law t u
    (fun b=>(field b:ℝ)) (label A) (distinct A cap) K (fun z _=>List.mem_finRange z) (beta F raw)
    (by exact_mod_cast hb) (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 clip) cert
    (Probability.locality A.D A.contacts t u (p raw cap) (GeomTable.c raw cap) (base A) (ready A) (chart A) _)
    cent positive (large s) (measurableSet_lt measurable_const continuous_norm.measurable) N (by exact_mod_cast hc : 0<(c:ℝ)) (by exact_mod_cast hc1) (by rwa [card]) confine
    (rare cent σ positive) keep (fun x _ b q ok => metric x b q (small x b q ok)) test
    (RepeatedStableGlue.stable A cap cent σ (large s) N keep generic test)
  have eq : observed (fun i => GenericCentres.rescale σ (cent i)) =
      (fun x => LocalFaces.labelledTriangles (Mode.unitSite cent σ x) Finset.univ) := by
    funext x
    unfold observed
    have pts : (fun i => (((GenericCentres.rescale σ (cent i)).1:ℝ)+(x i).re,((GenericCentres.rescale σ (cent i)).2:ℝ)+(x i).im))=Mode.unitSite cent σ x := by
      funext i
      simp only [GenericCentres.rescale,Mode.unitSite,Rat.cast_div]
    rw [pts]
  intro T h
  apply res T
  rwa [←eq]

end MostLikelyDelaunay.ProbReduction
