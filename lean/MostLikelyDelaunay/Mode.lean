-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.Original
import MostLikelyDelaunay.UnitScale
import MostLikelyDelaunay.CellReading
import MostLikelyDelaunay.ProbabilityObserve

set_option maxHeartbeats 1600000

namespace MostLikelyDelaunay.Mode
open GridSparseLabels GridEdgeListProducer GeometryLabels MeasureTheory
open CellRealization IncirclePolynomial LocalFaces ReadDecoder SiteProjection
open OrthogonalVisibility Probability
open scoped InnerProductSpace

instance graphDecidable (raw : List Arc) : DecidableRel (GridForest.graph (encoded raw)).Adj :=
  fun _ _ => decidable_of_iff _ GridForest.adj_mem.symm

def answer (raw : List Arc) {B : Type*} {m : ℕ} {D : Bars (names raw).length m}
    {I : Type*} [DecidableEq I] (order : List B) (H : GridCellContactModel.Contacts D)
    (vertices : B→Cells D→Fin 4→I) (T : Finset (Finset I)) :=
  Original.named raw (decodeFaces T (GridForest.graph (encoded raw)) order
    (fun _ => marked D H) vertices (fun _ _ => false))

noncomputable def design {I : Type*} (cent : I→GridCurves.Point) (σ : ℚ) (z : I→ℂ) (i : I) : Point :=
  ((cent i).1+(σ:ℝ)*(z i).re,(cent i).2+(σ:ℝ)*(z i).im)

noncomputable def unitSite {I : Type*} (cent : I→GridCurves.Point) (σ : ℚ) (z : I→ℂ) (i : I) : Point :=
  (((cent i).1:ℝ)/σ+(z i).re,((cent i).2:ℝ)/σ+(z i).im)

noncomputable def linear {n m : ℕ} {D : Bars n m} (H : GridCellContactModel.Contacts D)
    {B I : Type*} (t u : B→ℚ) (field : B→ℝ) (lab : B→Slots D→I) (b : B) (x : I→ℂ) :=
  Pattern.readout (CycleMarginals.flatten (NonconstantBlock.fieldCycles (cycle D (t b)) (marked D H) (-(field b))))
    (bridges D H (u b)) (state (lab b) (fun a z => inner ℝ (directionAt D (t b) (u b) a) z) x)

noncomputable local instance (L : Set ℂ) (x : I→ℂ) : DecidablePred (fun i => x i∉L) := Classical.decPred _

theorem every_mode {raw : List Arc} (simple : (raw++raw.map Prod.swap).Nodup)
    {D : Bars (names raw).length (encoded raw).length} (H : GridCellContactModel.Contacts D)
    {B : Type*} [Fintype B] [DecidableEq B] (order : List B)
    (xs : List GridCurves.Point) (cell : B→Cells D→Cell) (chart : ∀ b q, Chart xs (cell b q))
    (valid : ∀ b q,0<(cell b q).t ∧ (cell b q).t<1/4)
    (inj : Function.Injective (fun c : Σ _ : B, Cells D => (cell c.1 c.2).pos))
    (sep : ∀ c e : Σ _ : B, Cells D,c.1≠e.1 → 16≤LatticePacking.sqdist
      (LatticePacking.centre (cell c.1 c.2).pos) (LatticePacking.centre (cell e.1 e.2).pos))
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (t u : B→ℚ) (field : B→ℝ) (lab : B→Slots D→Label xs)
    (distinct : Function.Injective (fun q : Σ _ : B,Slots D => lab q.1 q.2))
    (b₀ : B) (listed : b₀∈order) (β : ℝ) (pos : 0<β) (cap : β≤1/2)
    (cert : CandidateDecoding.Certified μ (GridForest.graph (encoded raw)) (cycle D (t b₀)) (marked D H)
      (bridges D H (u b₀)) (field b₀) β)
    (locality : ∀ b q (x y : Label xs→ℂ), (∀ i∈CellReading.support chart b q,x i=y i) →
      linear H t u field lab b x q=linear H t u field lab b y q)
    (cent : Label xs→GridCurves.Point) {σ : ℚ} (hs : 0<σ)
    (L : Set ℂ) (hL : MeasurableSet L) (N : Set (Label xs→ℂ))
    (confine : 256*Fintype.card (Label xs)*ν.real L≤β)
    (rare : (Measure.pi (fun _ : Label xs => ν)).real N≤β/(8*2^Fintype.card (Σ _ : B,Cells D)))
    (keep : ∀ x∉N,let S:=Finset.univ.filter (fun i => x i∉L)
      StabilityFaces.Preserves (fun i : S => GridCurves.realPoint (xs.get i.val)) (fun i : S => design cent σ x i.val))
    (metric : ∀ x∉N,∀ b q,(∀ i∈CellReading.support chart b q,x i∉L) →
      ∃ h : ℝ,h≤1/800 ∧ h≤((cell b q).t:ℝ)/800 ∧
        ∀ i,LocalCircumdisk.radius (design cent σ x ((chart b q).vertex i)-GridCurves.realPoint (site (cell b q) i))≤h)
    (tests : ∀ x∉N,∀ b q,(∀ i∈CellReading.support chart b q,x i∉L) →
      let v:=fun a => design cent σ x ((chart b q).vertex a)
      let Δ:=incircle (v 0) (v 1) (v 2) (v 3)
      Δ≠0 ∧ linear H t u field lab b x q=decide (0<(-GeometryArea.hand (cell b q))*Δ))
    (stable : ∀ x y, x∉N → y∉N → (∀ i,x i∉L) → (∀ i,y i∉L) →
      (∀ b,linear H t u field lab b x=linear H t u field lab b y) →
      labelledTriangles (design cent σ x) Finset.univ=labelledTriangles (design cent σ y) Finset.univ) :
    ∀ mode,UnitScale.IsMode (Measure.pi (fun _ : Label xs => ν))
      (fun x => labelledTriangles (unitSite cent σ x) Finset.univ) mode →
      Original.maximum raw (answer raw order H (fun b q => (chart b q).vertex) mode) := by
  classical
  let G:=GridForest.graph (encoded raw)
  let ρ:=Measure.pi (fun _ : Label xs => ν)
  let g b:=CycleMarginals.flatten (NonconstantBlock.fieldCycles (cycle D (t b)) (marked D H) (-(field b)))
  let h b:=bridges D H (u b)
  let proj b a (z : ℂ):=inner ℝ (directionAt D (t b) (u b) a) z
  have laws b a : MeasurePreserving (proj b a) ν μ:=law _ (direction_unit ..)
  have each (b : B) : Function.Injective (lab b) := by
    intro a c e
    have eq : (⟨b,a⟩ : Σ _ : B,Slots D)=⟨b,c⟩ := distinct e
    exact congrArg Sigma.snd eq
  have one b := state_law ν μ (lab b) (each b) (proj b) (laws b)
  let f:=linear H t u field lab
  have measurableF b : Measurable (f b) := (Pattern.measurable_readout (g b) (h b)).comp (one b).measurable
  have independent:=independent_readouts ν μ lab distinct proj laws g h
  have pick b : ∃ s,∀ z,ρ.real ((f b) ⁻¹' {z}) ≤ ρ.real ((f b) ⁻¹' {s}) := by
    obtain ⟨s,_,best⟩ := Finset.exists_max_image Finset.univ (fun z => ρ.real ((f b) ⁻¹' {z})) Finset.univ_nonempty
    exact ⟨s,fun z => best z (Finset.mem_univ _)⟩
  choose s₀ best using pick
  have eqmass s : ρ.real ((f b₀) ⁻¹' {s})=BlockModes.mass μ
      (NonconstantBlock.fieldCycles (cycle D (t b₀)) (marked D H) (-(field b₀))) (h b₀) s :=
    pattern_probability ν μ _ (each b₀) _ (laws b₀) _ _ s
  have loss := (cert (s₀ b₀) (fun s => (eqmass s).symm.le.trans ((best b₀ s).trans_eq (eqmass _)))).2
  let faces x:=labelledTriangles (design cent σ x) Finset.univ
  have mask:=CellReading.mask chart inj sep
  obtain ⟨wit,hw⟩:=CellReading.unique_output (fun x => x∉N ∧ ∀ i,x i∉L)
    (fun x b => f b x) faces (fun x y hx hy eq => stable x y hx.1 hy.1 hx.2 hy.2 (congrFun eq)) s₀
  have observe x (hx : x∉N) b q (ok : ∀ i∈CellReading.support chart b q,x i∉L) :
      let v := (chart b q).vertex
      let Δ := incircle (design cent σ x (v 0)) (design cent σ x (v 1)) (design cent σ x (v 2)) (design cent σ x (v 3))
      let read := cellSign (faceTable (faces x) (fun j => (chart b j).vertex) (fun _ => false) q)
      (∀ z, read=some z → z=decide (0< (-GeometryArea.hand (cell b q))*Δ)) ∧
      (read=none → ∃ i,x i∈L ∧ LatticePacking.reaches (design cent σ x i) (cell b q).pos) := by
    let S:=Finset.univ.filter (fun i => x i∉L)
    obtain ⟨height,a,z,bound⟩:=metric x hx b q ok
    have tr:=tests x hx b q ok
    have ob := GeometryObservation.observe (chart b q) (valid b q) (design cent σ x) S
      (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩)
      (keep x hx) a z bound tr.1
    refine ⟨ob.1,fun hnone => ?_⟩
    obtain ⟨i,hi,hnear⟩:=ob.2 hnone
    exact ⟨i,by simpa [S] using hi,hnear⟩
  intro mode hm
  have ident (x : Label xs→ℂ) : labelledTriangles (unitSite cent σ x) Finset.univ=faces x :=
    UnitScale.unit_faces hs cent (fun i=>((x i).re,(x i).im))
  have hmode : UnitScale.IsMode ρ faces mode := (UnitScale.transport (μ:=ρ) ident mode).1 hm
  apply Original.maximum_names simple
  refine FaceTransfer.maximum_of_modal_faces ν 0 L hL G order (fun _ => marked D H) f measurableF independent s₀ best
    β pos cap b₀ listed (fun s bad => by rw [eqmass,eqmass];exact (loss s bad).2)
    (CellReading.support chart) locality mask.1 mask.2 _ inj sep (design cent σ) faces
    (fun b q => (chart b q).vertex) (fun _ _ => false) N confine rare ?_ ?_ wit
    (fun x eq hn clean => hw x ⟨hn,clean⟩ (funext eq)) mode hmode
  · intro x hx b q ok z seen
    exact (tests x hx b q ok).2.trans ((observe x hx b q ok).1 z seen).symm
  · intro x hx b q ok missing
    obtain ⟨i,out,near⟩:=(observe x hx b q ok).2 missing
    exact ⟨i,out,near⟩

end MostLikelyDelaunay.Mode
