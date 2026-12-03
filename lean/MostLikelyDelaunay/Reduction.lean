-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.SingleSchedule
import MostLikelyDelaunay.SingleStableGlue
import MostLikelyDelaunay.ProbabilityLocality

set_option maxHeartbeats 1600000

namespace MostLikelyDelaunay.Reduction
open MeasureTheory IncirclePolynomial GeometryLabels CandidateTemplate Enumerated
open GridEdgeListProducer GridSparseLabels SingleConstruction Probability SingleSchedule
open scoped InnerProductSpace

abbrev Faces (n : ℕ) := Finset (Finset (Fin n))

noncomputable def observed {n : ℕ} (y : Fin n → GridCurves.Point) (x : Fin n → ℂ) : Faces n :=
  LocalFaces.labelledTriangles (fun i => (((y i).1:ℝ)+(x i).re,((y i).2:ℝ)+(x i).im)) Finset.univ

def Modal {n : ℕ} (ν : Measure ℂ) (y : Fin n → GridCurves.Point) (T : Faces n) : Prop :=
  UnitScale.IsMode (Measure.pi (fun _ : Fin n => ν)) (observed y) T

theorem exists_mode {n : ℕ} (ν : Measure ℂ) (y : Fin n → GridCurves.Point) : ∃ T, Modal ν y T := by
  classical
  obtain ⟨T,_,maximal⟩:=Finset.exists_max_image (Finset.univ : Finset (Faces n))
    (fun t => (Measure.pi (fun _ : Fin n => ν)).real ((observed y) ⁻¹' {t})) Finset.univ_nonempty
  exact ⟨T,fun u=>maximal u (Finset.mem_univ _)⟩

noncomputable def decode {raw : List Arc} (A : Template raw) (cap : ℕ) :=
  Mode.answer raw (List.finRange (table cap).length) A.contacts (fun b q=>(chart A b q).vertex)

noncomputable local instance (L : Set ℂ) (x : I→ℂ) : DecidablePred (fun i => x i∉L) := Classical.decPred _

theorem assemble {raw : List Arc} (A : Template raw) (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : Valid F ν μ)
    (law : ∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z=>inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν≪volume)
    (deg : Degree raw) (sim : Simple raw) (v : Fin (names raw).length)
    (σ : ℚ) (positive : 0<σ)
    (cent : Label (sites raw (bound F raw))→GridCurves.Point)
    (keep : ∀ x ∉ exceptional A (tolerance F A) σ cent,
      let S:=Finset.univ.filter (fun i => x i∉large (SingleSchedule.index F raw))
      StabilityFaces.Preserves (fun i:S=>GridCurves.realPoint ((sites raw (bound F raw)).get i.val))
        (fun i:S=>Mode.design cent σ x i.val))
    (metric : ∀ x,∀ b : Block (bound F raw),∀ q : Cells A.D,
      (∀ i,‖x ((chart A b q).vertex i)‖≤(2:ℝ)^SingleSchedule.index F raw) →
      ∃ h : ℝ, h≤1/800 ∧ h≤((cell A b q).t:ℝ)/800 ∧ ∀ j,
      LocalCircumdisk.radius (Mode.design cent σ x ((chart A b q).vertex j)-GridCurves.realPoint (site (cell A b q) j))≤h)
    (tested : ∀ x : Label (sites raw (bound F raw))→ℂ,∀ b : Block (bound F raw),∀ q : Cells A.D,
      (∀ i,‖x ((chart A b q).vertex i)‖≤(2:ℝ)^SingleSchedule.index F raw) →
      (tolerance F A:ℝ) < |GeometryFieldSigns.score A.contacts t u field (label A) b x q| →
      let p:=Mode.design cent σ x
      let l:=(chart A b q).vertex
      let Δ:=incircle (p (l 0)) (p (l 1)) (p (l 2)) (p (l 3))
      Δ≠0 ∧ Mode.linear A.contacts t u (fun b => (field b:ℝ)) (label A) b x q =
        decide (0< -GeometryArea.hand (cell A b q)*Δ)) :
    ∀ mode,Modal ν (fun i => GenericCentres.rescale σ (cent i)) mode → Original.maximum raw (decode A (bound F raw) mode) := by
  classical
  let cap:=bound F raw
  let N:=exceptional A (tolerance F A) σ cent
  let s:=SingleSchedule.index F raw
  obtain ⟨_,_,hb,clip,⟨b,good⟩,confine,rare⟩:=SingleSchedule.budgets A F ν μ V law tail ac deg sim v
  have generic (x) (hx : x∉N) : StabilityFaces.NoCollinear (Mode.design cent σ x) :=
    by_contra fun bad => hx (.inr bad)
  have small (x : Label (sites raw cap)→ℂ) (b : Block cap) (q : Cells A.D)
      (ok : ∀ i∈CellReading.support (chart A) b q,x i∉large s) (i : Fin 4) : ‖x ((chart A b q).vertex i)‖≤(2:ℝ)^s :=
    le_of_not_gt (ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have test (x) (hn : x∉N) (d : Block cap) (q : Cells A.D) (ok : ∀ i∈CellReading.support (chart A) d q,x i∉large s) :=
    tested x d q (small x d q ok) (lt_of_not_ge fun near => hn (.inl ⟨d,q,near⟩))
  have res:=Mode.every_mode sim A.contacts (List.finRange (table cap).length) (sites raw cap)
    (cell A) (chart A) (valid_cell A) (injective A cap) (separation A cap) ν μ law t u
    (fun b=>(field b:ℝ)) (label A) (distinct A cap) b (List.mem_finRange _) (beta F raw)
    (by exact_mod_cast hb) (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 clip) good
    (Probability.locality A.D A.contacts t u (p raw cap) (c raw cap) (base A) (ready A) (chart A) _)
    cent positive (large s) (measurableSet_lt measurable_const continuous_norm.measurable) N confine
    (rare cent σ positive) keep (fun x _ b q ok => metric x b q (small x b q ok)) test
    (SingleStableGlue.stable A cap cent σ (large s) N keep generic test)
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

end MostLikelyDelaunay.Reduction
