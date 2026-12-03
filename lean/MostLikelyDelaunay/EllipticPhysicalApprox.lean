-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticPhysicalLaw
import MostLikelyDelaunay.ProbMode

set_option maxHeartbeats 1600000
namespace MostLikelyDelaunay.EllipticPhysicalApprox
open Mode ProbMode EllipticPhysicalLaw EllipticLayout
open EllipticPhysical (markScale)
open GridSparseLabels GridEdgeListProducer GeometryLabels MeasureTheory
open CellRealization IncirclePolynomial LocalFaces ReadDecoder SiteProjection
open OrthogonalVisibility Probability

noncomputable local instance (L : Set ℂ) (x : I→ℂ) : DecidablePred (fun i => x i∉L) := Classical.decPred _

theorem every_qualified {raw : List Arc} (simple : (raw++raw.map Prod.swap).Nodup)
    {D : Bars (names raw).length (encoded raw).length} (H : GridCellContactModel.Contacts D)
    {B : Type*} [Fintype B] [DecidableEq B] (order : List B)
    (xs : List GridCurves.Point) (cell : B→Cells D→Cell) (chart : ∀ b q, Chart xs (cell b q))
    (valid : ∀ b q,0<(cell b q).t ∧ (cell b q).t<1/4)
    (inj : Function.Injective (fun c : Σ _ : B, Cells D => (cell c.1 c.2).pos))
    (sep : ∀ c e : Σ _ : B, Cells D,c.1≠e.1 → 16≤LatticePacking.sqdist
      (LatticePacking.centre (cell c.1 c.2).pos) (LatticePacking.centre (cell e.1 e.2).pos))
    (M : ℂ ≃L[ℝ] ℂ) (ξ : Measure ℂ) [IsProbabilityMeasure ξ] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ,‖w‖=1 → ξ.map (fun z => inner ℝ w z)=μ)
    (t u : B→ℚ) (field : B→ℝ) (lab : B→Slots D→Label xs)
    (distinct : Function.Injective (fun q : Σ _ : B,Slots D => lab q.1 q.2))
    (K : Finset B) (listed : ∀ b∈K, b∈order) (β : ℝ) (pos : 0<β) (cap : β≤1/2)
    (cert : ∀ b₀∈K, CandidateDecoding.Certified μ (GridForest.graph (encoded raw)) (cycleData M D (t b₀)) (marked D H)
      (bridgeData M D H (u b₀)) ((field b₀)/markScale M (t b₀)) β)
    (locality : ∀ b q (x y : Label xs→ℂ), (∀ i∈CellReading.support chart b q,x i=y i) →
      linear H t u field lab b x q=linear H t u field lab b y q)
    (cent : Label xs→GridCurves.Point) {σ : ℚ} (hs : 0<σ)
    (L : Set ℂ) (hL : MeasurableSet L) (N : Set (Label xs→ℂ))
    {c : ℝ} (hc : 0<c) (hc' : c≤1)
    (copies : Real.log (1/c)+4≤(K.card:ℝ)*β) (confine : 64*Fintype.card (Label xs)*(ξ.map M).real L≤1)
    (rare : (Measure.pi (fun _ : Label xs => ξ.map M)).real N≤c/(8*2^Fintype.card (Σ _ : B,Cells D)))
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
    ∀ mode,Qualified (Measure.pi (fun _ : Label xs => ξ.map M)) c
      (fun x => labelledTriangles (unitSite cent σ x) Finset.univ) mode →
      Original.maximum raw (answer raw order H (fun b q => (chart b q).vertex) mode) := by
  classical
  let G:=GridForest.graph (encoded raw)
  let ρ:=Measure.pi (fun _ : Label xs => ξ.map M)
  let g b:=blocks M H (t b) (field b)
  let h b:=bridgeData M D H (u b)
  let project b:=proj M D (t b) (u b)
  have laws b a : MeasurePreserving (project b a) (ξ.map M) μ :=
    projection M ξ μ law (direction_unit D (t b) (u b) a)
  have each (b : B) : Function.Injective (lab b) := by
    intro a c e
    have eq : (⟨b,a⟩ : Σ _ : B,Slots D)=⟨b,c⟩ := distinct e
    exact congrArg Sigma.snd eq
  have one b := state_law (ξ.map M) μ (lab b) (each b) (project b) (laws b)
  let f:=linear H t u field lab
  have measurableF b : Measurable (f b) := by
    change Measurable (linear H t u field lab b)
    rw [linear_eq M]
    exact (Pattern.measurable_readout (g b) (h b)).comp (one b).measurable
  have independent:=EllipticPhysicalLaw.independent M ξ μ law H t u field lab distinct
  have pick b : ∃ s,∀ z,ρ.real ((f b) ⁻¹' {z}) ≤ ρ.real ((f b) ⁻¹' {s}) := by
    obtain ⟨s,_,best⟩ := Finset.exists_max_image Finset.univ (fun z => ρ.real ((f b) ⁻¹' {z})) Finset.univ_nonempty
    exact ⟨s,fun z => best z (Finset.mem_univ _)⟩
  choose s₀ best using pick
  have eqmass (b₀ : B) s : ρ.real ((f b₀) ⁻¹' {s})=BlockModes.mass μ
      (NonconstantBlock.fieldCycles (cycleData M D (t b₀)) (marked D H) (-((field b₀)/markScale M (t b₀)))) (h b₀) s :=
    by simpa only [neg_div] using probability M ξ μ law H t u field lab b₀ (each b₀) s
  have loss (b₀ : B) (inside : b₀∈K) := ((cert b₀ inside) (s₀ b₀) (fun s => (eqmass b₀ s).symm.le.trans ((best b₀ s).trans_eq (eqmass b₀ _)))).2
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
  have hmode : Qualified ρ c faces mode := by rwa [funext ident] at hm
  apply Original.maximum_names simple
  refine AmplifiedFaces.maximum_of_qualified_faces (ξ.map M) 0 L hL G order (fun _ => marked D H) f measurableF independent s₀ best
    β pos cap K listed (fun b h s bad => by rw [eqmass,eqmass];exact (loss b h s bad).2)
    (CellReading.support chart) locality mask.1 mask.2 _ inj sep (design cent σ) faces
    (fun b q => (chart b q).vertex) (fun _ _ => false) N hc hc' copies confine rare ?_ ?_ wit
    (fun x eq hn clean => hw x ⟨hn,clean⟩ (funext eq)) mode hmode
  · intro x hx b q ok z seen
    exact (tests x hx b q ok).2.trans ((observe x hx b q ok).1 z seen).symm
  · intro x hx b q ok missing
    obtain ⟨i,out,near⟩:=(observe x hx b q ok).2 missing
    exact ⟨i,out,near⟩

end MostLikelyDelaunay.EllipticPhysicalApprox
