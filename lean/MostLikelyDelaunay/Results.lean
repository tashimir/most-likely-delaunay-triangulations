-- Supports "Which results are verified in Lean, and under which hypotheses?" in the paper.
import MostLikelyDelaunay.AdditiveSampling
import MostLikelyDelaunay.BridgeExpansion
import MostLikelyDelaunay.CauchyLogTails
import MostLikelyDelaunay.CauchySeparation
import MostLikelyDelaunay.CentreRank
import MostLikelyDelaunay.ComplementsAdditive
import MostLikelyDelaunay.ComplementsHull
import MostLikelyDelaunay.ComplementsHullEdges
import MostLikelyDelaunay.CompletionCells
import MostLikelyDelaunay.CycleFormula
import MostLikelyDelaunay.DensityUniformLimit
import MostLikelyDelaunay.DeterministicMachine
import MostLikelyDelaunay.DeterministicTheorems
import MostLikelyDelaunay.Diffuse
import MostLikelyDelaunay.DisksRational
import MostLikelyDelaunay.EllipticRandomized
import MostLikelyDelaunay.FieldGap
import MostLikelyDelaunay.FieldPerturbation
import MostLikelyDelaunay.GaussianFourHull
import MostLikelyDelaunay.GaussianFourSites
import MostLikelyDelaunay.GridRawContactGeometry
import MostLikelyDelaunay.GridTheorem
import MostLikelyDelaunay.HardnessTheorems
import MostLikelyDelaunay.HeavyTailsBeta
import MostLikelyDelaunay.HeavyTailsLog
import MostLikelyDelaunay.HeavyTailsSingular
import MostLikelyDelaunay.HullHardnessBoundary
import MostLikelyDelaunay.HullHardnessLabels
import MostLikelyDelaunay.LawsCauchy
import MostLikelyDelaunay.LawsDisk
import MostLikelyDelaunay.LawsGaussian
import MostLikelyDelaunay.LawsRadial
import MostLikelyDelaunay.LawsScaling
import MostLikelyDelaunay.LawsSqrt
import MostLikelyDelaunay.LineProposition
import MostLikelyDelaunay.LineTheorem
import MostLikelyDelaunay.LocalStability
import MostLikelyDelaunay.LogConfinement
import MostLikelyDelaunay.LogConfinementCopies
import MostLikelyDelaunay.LogConfinementTheorem
import MostLikelyDelaunay.NegativePlanar
import MostLikelyDelaunay.NegativeScalar
import MostLikelyDelaunay.OneBlock
import MostLikelyDelaunay.Promises
import MostLikelyDelaunay.PromisesGeneral
import MostLikelyDelaunay.PromisesIdeal
import MostLikelyDelaunay.QuantileCouplingLemma
import MostLikelyDelaunay.RadialHardness
import MostLikelyDelaunay.RandomizedCollapse
import MostLikelyDelaunay.RemarksPerturbation
import MostLikelyDelaunay.RemarksSampling
import MostLikelyDelaunay.SamplingMachine
import MostLikelyDelaunay.ScalarBlock
import MostLikelyDelaunay.ScalarWeights
import MostLikelyDelaunay.SingleGaussian
import MostLikelyDelaunay.SortingLower
import MostLikelyDelaunay.SortingStrict
import MostLikelyDelaunay.Stability
import MostLikelyDelaunay.StabilityMachine
import MostLikelyDelaunay.StandaloneAmplified
import MostLikelyDelaunay.StandaloneAmplifiedFailure
import MostLikelyDelaunay.StandaloneConstruction
import MostLikelyDelaunay.StandaloneEveryGraph
import MostLikelyDelaunay.StandaloneFailureBound
import MostLikelyDelaunay.StandaloneLayout
import MostLikelyDelaunay.Translation
import MostLikelyDelaunay.UniformDensity

namespace MostLikelyDelaunay.Results

open MeasureTheory Reduction TypeClassifier GaussianFourGeometry GaussianFourCoordinates in
open GaussianFourSymmetry GaussianFourEvent GaussianShift GaussianFour StabilityFaces in
open StabilityGeneric IncirclePolynomial in

theorem four_site_centre_type :
    classify (fun i => GridCurves.realPoint (centres i))=some centreFaces ∧
    ∃ U : Finset (Faces 4),U.card=6 ∧ ∀ F∈U,
      (base 8).real (actualEvent centreFaces)<(base 8).real (actualEvent F) :=
  GaussianFourSites.four_site_centre_type

open GaussianFourGeometry GaussianFourSites IncirclePolynomial StabilityFaces StabilityGeneric in
open TypeClassifier GaussianFourEvent GaussianShift GaussianFour in

theorem quadrilateral_types_outrank_centre_type :
    (GaussianFourHull.vertices (fun i => GridCurves.realPoint (centres i))).card=3 ∧
    ∀ (p : Sites (Fin 4)) (T : Reduction.Faces 4), classify p=some T →
      (GaussianFourHull.vertices p).card=4 →
      (base 8).real (actualEvent centreFaces)<(base 8).real (actualEvent T) :=
  GaussianFourHull.quadrilateral_types_outrank_centres

open GaussianFourGeometry GaussianFourSites IncirclePolynomial StabilityFaces StabilityGeneric in
open TypeClassifier GaussianFourEvent GaussianShift GaussianFour in

theorem four_site_hull_type_probability {p : Sites (Fin 4)} {T : Reduction.Faces 4}
    (g : classify p=some T) :
    let value := (base 8).real (actualEvent T)
    ((GaussianFourHull.vertices p).card=4 ∧ 0.1039≤value ∧ value≤0.1124) ∨
      ((GaussianFourHull.vertices p).card=3 ∧ 0.0835≤value ∧ value≤0.0920) :=
  GaussianFourHull.hull_type_probability g

open RankConclusion CountingMode RankNeighborhood RankPerturb RationalMode TieWitness TypeMaximum in
open LineDensity Filter Set in
open scoped Topology in

theorem centre_rank : ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, MeasuresRank (means n) L ∧
    ∀ U ∈ 𝓝 (means n), ∃ q : Fin (n+n)→ℚ, let b : Vector (n+n) := fun i=>(q i : ℝ)
      b∈U ∧ MeasuresRank b L ∧ ∃ t∈types n,∀ s∈types n,s≠t → prob b s<prob b t :=
  CentreRank.centre_rank

open MeasureTheory ClassesNative HardnessCore HardnessSearch in
open Relative (fraction) in

theorem gaussian_mode_search_np_hard (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (ModeSearch PlanarGaussian.law) :=
  HardnessTheorems.gaussian_mode_search_np_hard hard

open MeasureTheory ClassesNative HardnessCore HardnessSearch in
open Relative (fraction) in

theorem gaussian_decaying_factor_search_np_hard {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (Search PlanarGaussian.law (fraction ε)) :=
  HardnessTheorems.gaussian_decaying hε lε hard

open WordMachine HardnessCore ClassicalSubsetSum HullSpec HullHardnessWords HullHardnessMachine in
open HullHardness in

theorem hull_mode_search_np_hard (hard : ClassicalHypotheses.SubsetSumHard) :
    SearchHard HullLabelSearch ∧ SearchHard HullBoundarySearch :=
  ComplementsHull.hull_mode_search_np_hard hard

open MeasureTheory HullSpec HullHardnessWords HullHardness HullTheoremLaw HullTheoremLabels in
open HullLabelDecoder in

theorem hull_label_search_np_hard (hard : ClassicalHypotheses.SubsetSumHard) :
    HardnessCore.SearchHard HullLabelSearch :=
  HullHardnessLabels.hull_label_search_np_hard hard

open MeasureTheory HullSpec HullHardnessWords HullHardness HullHardnessLabels HullTheoremLaw in
open HullTheoremLabels HullLabelDecoder HullCyclic HullAntiConcentration HullJitterCoupling in
open HullFixedLabels ProbabilityTheory in
open HullJitterTriples (location) in

theorem hull_cyclic_order_search_np_hard (hard : ClassicalHypotheses.SubsetSumHard) :
    HardnessCore.SearchHard HullBoundarySearch :=
  HullHardnessBoundary.hull_cyclic_order_search_np_hard hard

open WordMachine HardnessCore ClassicalSubsetSum HullSpec HullHardnessWords HullHardnessMachine in
open HullHardness in

theorem hull_one_call_reduction : ∃ A b : ℕ,∀ w : Word,
    (execute ComplementsHull.hullAsk w []).val.length+(execute ComplementsHull.hullAsk w []).cost≤A*(w.length+1)^b ∧
    (∀ r,(execute ComplementsHull.hullTell w r).val.length+(execute ComplementsHull.hullTell w r).cost≤A*(w.length+r.length+1)^b) ∧
    (∃ r,HullLabelSearch (execute ComplementsHull.hullAsk w []).val r ∧ r.length≤A*(w.length+1)^b) ∧
    (∃ r,HullBoundarySearch (execute ComplementsHull.hullAsk w []).val r ∧ r.length≤A*(w.length+1)^b) ∧
    (∀ r,HullLabelSearch (execute ComplementsHull.hullAsk w []).val r →
      (w∈SubsetSum ↔ (execute ComplementsHull.hullTell w r).val.headD false=true)) ∧
    (∀ r,HullBoundarySearch (execute ComplementsHull.hullAsk w []).val r →
      (w∈SubsetSum ↔ (execute ComplementsHull.hullTell w r).val.headD false=true)) :=
  ComplementsHull.hull_one_call_reduction

open MeasureTheory Set in

abbrev LogarithmicTailCondition (q : ℕ → ℝ) : Prop :=
  LogConfinement.TailLaw q

open MeasureTheory ClassesNative HardnessCore HardnessSearch in
open Relative (fraction) in

theorem radial_mode_search_np_hard (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm))
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) : SearchHard (ModeSearch ν) :=
  HardnessTheorems.radial_mode_search_np_hard ν hm pos upper radial density tail hard

open MeasureTheory Polynomial in

theorem confinement_criterion {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    (LogConfinement.TailLaw (LogConfinement.tail μ norm) ↔ ∃ a : ℝ, 0<a ∧ Integrable (fun z : E => (Real.log (1+‖z‖))^a) μ) ∧
    (LogConfinement.TailLaw (LogConfinement.tail μ norm) ↔ ∃ p : Polynomial ℝ, ∀ n : ℕ, 1≤n →
      1/2≤LogConfinement.allInside μ norm n ((2:ℝ)^(p.eval (n:ℝ)))) :=
  LogConfinement.confinement_criterion μ

open MeasureTheory ProbabilityTheory Set in

theorem confinement_independent_copies {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} {Z : Fin n → Ω → E} (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (hmarg : ∀ i, μ.map (Z i)=ν) {X : E → ℝ} (hX : Measurable X) (b : ℝ) :
    μ.real {ω | ∀ i, X (Z i ω) ≤ b}=LogConfinement.allInside ν X n b :=
  LogConfinement.independent_copies μ ν hm hi hmarg hX b

open GridCurves GridEdgeListProducer GridSparseLabels GridSparseLabelBits GridSparseTableBits in
open GridSparsePipeline GridDiskPacked PlaneEmbeddingForest BitGridInputEmbedding PlaneLayoutGrid in
open PlaneLayoutDrawing OrthogonalVisibility RoutingInput CellRealization in

theorem contact_layout :
    ∃ C k : ℕ, ∀ raw : List Arc, ∀ {t u : ℚ}, (0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
      (∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3) →
      (raw++raw.map Prod.swap).Nodup → (∀ v∈roots (encoded raw),Spherical (encoded raw) v) →
      ∃ r, (GridSparseEndToEnd.construct raw t u).val=some r ∧ Certified raw r ∧ GridRawContactGeometry.Realizes raw t u r ∧
        r.cells.length≤96643*((names raw).length+1)^3 ∧
        (GridSparseEndToEnd.construct raw t u).cost≤C*(inputSize raw t u+1)^k :=
  GridRawContactGeometry.contact_layout

set_option maxRecDepth 4096 in
open WordMachine TMTable TMCall LayoutCode GridAssembly SingleSchedule PlaneLayoutGrid in
open PlaneLayoutDrawing MeasureTheory in

theorem contact_layout_machine (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : Valid F ν μ) :
    ∃ (R : Routine) (C k : ℕ), ∀ (w : Word) (hw : ClassesEncoding.Legal w),
      let g : GraphShape.Graph:=⟨(ClassesEncoding.decode w).val.1,hw.1,hw.2.1,hw.2.2⟩
      ∃ out : Output,agrees F g out ∧ GridTheorem.Halted R w (C*(w.length+1)^k) (enc out) :=
  GridTheorem.from_graph F ν μ V

open WordMachine TMCall LayoutCode LayoutLists LayoutIndex SiteFractions in
open CompletionMachine (toXY fromXY toXY_val) in
open GridCurves (Point) in
open VoronoiSegment (sq) in
open GridTheorem (Halted) in

theorem cell_completion : ∃ (R : Routine) (C k : ℕ),
    (∀ w : Word, ∃ out, Halted R w (C*(w.length+1)^k) out) ∧
    ∀ cells : List (List Point), CompletionCells.Decision cells →
      let w := enc cells
      let out := CompletionTheorem.output cells.flatten (cells.map CompletionCells.centreOf)
      CompletionTheorem.Specification cells.flatten (cells.map CompletionCells.centreOf) ∧
      out.length ≤ 8*cells.length+4 ∧
      (∀ p ∈ out, RationalClearanceBits.pointBound p (C*(w.length+1)^k)) ∧
      Halted R w (C*(w.length+1)^k) (enc out) :=
  CompletionCells.cell_completion

open GridCurves CellRealization GeometryFields GeometryLabels GeometryFieldCost VaryingBudget in
open VaryingPlacement VaryingNearTie VaryingMarks MeasureTheory Strip StabilityFaces in
open RationalClearanceBits StabilityPrecision StabilityConstants in
open IncircleStability (Box) in

theorem local_stability {J : Type*} [Fintype J] {n B R T : ℕ}
    (p : Fin n→Point) (ms : List Mark) (cells : J→Cell) (atSite : J→Fin 4→Fin n)
    (four : ∀ j,Function.Injective (atSite j)) (read : ∀ j i,p (atSite j i)=site (cells j) i)
    (param : ∀ j,0<(cells j).t ∧ (cells j).t<1/4)
    (baseWidth : ∀ i,pointBound (p i) B) (fieldWidth : ∀ m∈ms,bounded m.2 B)
    (fields : ∀ m∈ms,|m.2|<1/2) (r τ : ℚ) (hr:1≤r) (hτ:0<τ) (ht:τ<1)
    (br:bounded r R) (bt:bounded τ T) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {G : ℝ} (hg:0≤G) (strips:BoundedStrips ν G) :
    let rs:=rStar B
    let CP:=constP B
    let σ:=scale B R T
    let μ:=VaryingPlacement.centres p ms σ τ
    let ζ:=VaryingPlacement.residual p ms σ τ
    let d (i : Fin n):=VaryingMarks.shift ms (p i)
    let X (w : Fin n→ℂ) (i : Fin n):=observed p ms σ τ w i
    let pos (w : Fin n→ℂ) (i : Fin n) := ((X w i).re,(X w i).im)
    let Λ (w : Fin n→ℂ) (j : J):=score (cells j) (PlacementStability.threshold p ms (atSite j)) (w ∘ atSite j)
    let Γ (q : Fin n→IncirclePolynomial.Point) (j : J):=(-GeometryArea.hand (cells j)/4)*
      IncirclePolynomial.incircle (q (atSite j 0)) (q (atSite j 1)) (q (atSite j 2)) (q (atSite j 3))
    let P (i : Fin n):=realPoint (p i)
    let width:=5*(4*B+3*exponent B (R+2) T+T+6*Nat.clog 2 (n+1)+13)+8
    (0<rs ∧ rs≤1 ∧ 1≤CP ∧ 1/rs=2^(100*(B+1)) ∧ CP=2^(100*(B+1))) ∧
    (∀ a b c,GridCurves.orient (p a) (p b) (p c)≠0 → rs≤|GridCurves.orient (p a) (p b) (p c)|) ∧
    (∀ a b c e,GridCurves.incircle (p a) (p b) (p c) (p e)≠0 →
      rs≤|GridCurves.incircle (p a) (p b) (p c) (p e)|) ∧
    (∀ (q : Fin n→IncirclePolynomial.Point) (u : ℝ),u≤1 →
      (∀ a b c,Box u (q a-P a) → Box u (q b-P b) → Box u (q c-P c) →
        |IncirclePolynomial.orient (q a) (q b) (q c)-GridCurves.orient (p a) (p b) (p c)|≤CP*u) ∧
      (∀ a b c e,Box u (q a-P a) → Box u (q b-P b) → Box u (q c-P c) → Box u (q e-P e) →
        |IncirclePolynomial.incircle (q a) (q b) (q c) (q e)-GridCurves.incircle (p a) (p b) (p c) (p e)|
          ≤CP*u) ∧
      (∀ j,(∀ i,Box u (q (atSite j i)-P (atSite j i))) →
        |Γ q j-Γ P j-GeometryLinear.linear (cells j) (fun i=>q (atSite j i)-P (atSite j i))|
          ≤CP*u^2)) ∧
    (σ=1/2^exponent B (R+2) T ∧ 0<σ ∧ σ≤min (rs/400) τ/(2*CP*(r+2)^2)) ∧
    (∀ i,σ • μ i=p i+σ • d i+ζ i ∧ |(ζ i).1|<σ*τ/32 ∧ |(ζ i).2|<σ*τ/32 ∧ ‖complexOf (d i)‖<1/2 ∧
      (d i=0 ∨ ∃ c f,(c,f)∈ms ∧ site c 3=p i ∧ d i=f • rayQ c 3)) ∧
    (∀ w i,X w i=(σ:ℝ) • (complexOf (μ i)+w i)) ∧
    Function.Injective μ ∧ GenericPosition.general (Finset.univ.image μ) ∧
    (∀ i,(LayoutCode.enc (μ i).1).length≤width ∧ (LayoutCode.enc (μ i).2).length≤width) ∧
    (∀ᵐ w ∂Measure.pi (fun _ : Fin n=>ν), NoCollinear (pos w) ∧ StabilityGeneric.NoCocircular (pos w)) ∧
    (∀ (w : Fin n→ℂ) i,‖w i‖≤r →
       ‖X w i-complexOf (p i)‖<(σ:ℝ)*((r:ℝ)+2) ∧
       (σ:ℝ)*((r:ℝ)+2)≤(rs:ℝ)/(800*(CP:ℝ)) ∧ (rs:ℝ)/(800*(CP:ℝ))≤1/800) ∧
    (∀ w : Fin n→ℂ, Preserves (fun i : {i : Fin n // ‖w i‖≤r}=>P i.val) (fun i=>pos w i.val)) ∧
    (∀ (w : Fin n→ℂ) (j : J), (∀ i,‖w (atSite j i)‖≤r) →
       |Γ (pos w) j/(σ:ℝ)-Λ w j|<τ ∧ ((τ:ℝ) < |Λ w j| → (0<Γ (pos w) j ↔ 0<Λ w j))) ∧
    (Measure.pi (fun _ : Fin n=>ν)).real {w | ∃ j,|Λ w j|≤τ} ≤ 2*G*Fintype.card J*τ :=
  LocalStability.local_geometric_stability p ms cells atSite four read param baseWidth fieldWidth
    fields r τ hr hτ ht br bt ν hg strips

open LayoutCode SiteFractions SiteFields WordMachine VaryingPlacement StabilityConstants in

theorem local_stability_machine_output (B R T : ℕ) (τ : ℚ) (ms : List RawMark) (xs : List XY)
    (hm : ∀ m∈ms,validMark m) (hx : ∀ x∈xs,good x) {n : ℕ} (p : Fin n→GridCurves.Point)
    (input : xs.map xy=List.ofFn p) :
    ∃ ys : List XY,
      (execute StabilityMachine.stability.tm (enc ((B,R,T),τ,ms,xs)) []).val=enc ((rStar B,constP B,scale B R T),ys) ∧
      (∀ y∈ys,good y) ∧ ys.map xy=List.ofFn (centres p (ms.map mark) (scale B R T) τ) :=
  StabilityMachine.prints B R T τ ms xs hm hx p input

open LayoutCode SiteFractions SiteFields WordMachine VaryingPlacement StabilityConstants in

theorem local_stability_machine_time : ∃ C k : ℕ,∀ w : Word,
    (execute StabilityMachine.stability.tm w []).val.length+(execute StabilityMachine.stability.tm w []).cost≤C*(w.length+1)^k :=
  StabilityMachine.bit_time

open MeasureTheory Filter in
open scoped Topology in
open DensityStability in

theorem near_density_symmetric_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0 ≤ g x) (hg : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a b c : ℝ) (ha : 1/2 ≤ a) :
    MeasurePreserving (fun x : ℝ => -x) (WeightInstances.affineLaw μ a b c)
      (WeightInstances.affineLaw μ a b c) ∧
    WeightInstances.affineLaw μ a b c =
      volume.withDensity (fun y => ENNReal.ofReal (mixture μ g ((y,a),(b,c)))) ∧
    Continuous (fun y : ℝ => mixture μ g ((y,a),(b,c))) ∧
    ∀ y : ℝ, 0 ≤ mixture μ g ((y,a),(b,c)) ∧ mixture μ g ((y,a),(b,c)) ≤ G :=
  DensityUniformLimit.symmetric_continuous_density μ gm h0 hg hlaw hsym a b c ha

open MeasureTheory Filter in
open scoped Topology in
open DensityStability in

theorem near_density_uniform_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0 ≤ g x) (hg : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x))) :
    ∀ ε>0, ∃ r>0, ∀ a b c : ℝ, |a-1| < r → |b| < r → |c| < r → ∀ y : ℝ,
      |mixture μ g ((y,a),(b,c)) - mixture μ g ((y,1),(0,0))| < ε :=
  DensityUniformLimit.uniform_limit μ gm h0 hg hlaw

open MeasureTheory DensityStability LocalDensityResponse WeightInstances in

theorem near_density_window (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0 ≤ g x) (hcap : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x))) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ ∀ a b c : ℝ, |a-1| ≤ r → |b| ≤ r → |c| ≤ r →
      Nonempty (Window (affineLaw μ a b c) (∫ u, g u ∂μ) r G) :=
  UniformDensity.uniform_window μ gm h0 hcap hlaw

open MeasureTheory in
open scoped ENNReal in

theorem weight_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ} {G C₀ : ℝ}
    (gm : Measurable g) (h0 : ∀ x, 0 ≤ g x) (hcap : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hC : 0 < C₀) :
    ∃ r t₁ : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < t₁ ∧ t₁ < 1/4 ∧
      UniformWeights.Bounds μ C₀ (∫ x, g x ^ 2) r G t₁ :=
  ScalarWeights.weight_bounds μ gm h0 hcap hlaw hsym hC

open MeasureTheory in
open scoped BigOperators in
open CellTests BlockLaw Pattern CycleMarginals BridgeWeights in

theorem block_expansion {V β : Type*} {C : V → Type*}
    [Fintype V] [∀ v, Fintype (C v)] [Fintype β] [DecidableEq (Sigma C)] [DecidableEq β]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (g : (v : V) → LinearCycle (C v))
    (h : Bridges (Sigma C) β) (s : Sigma C ⊕ β → Bool)
    {a b c ax bx cx C₀ D G t t' : ℝ} (H : BridgeExpansion.Homogeneous (flatten g) h a b c ax bx cx)
    (P : FixedBridges.Parameters μ (flatten g) h C₀ D G t t')
    (hp : ∀ x q, q = h.left x ∨ q = h.right x → q ≠ (flatten g).predecessor q)
    (m : ℕ) (hm : Fintype.card (Sigma C) ≤ m) (hn : Fintype.card β ≤ m)
    (ht : t' ≤ t) (hsize : (m:ℝ)*Truncation.mean μ t ≤ 1) :
    |(2:ℝ)^Fintype.card (Sigma C ⊕ β) * ((sharedLaw μ).prod (privateLaw μ)).real
      (readout (flatten g) h ⁻¹' {s}) -
      ((∏ v, FieldLaw.normalized μ (g v) (fun q => s (.inl ⟨v,q⟩))) +
        weight μ a b c ax (-cx) bx * (∑ x, signOf (s (.inr x)) * signOf (s (.inl (h.left x)))) -
        weight μ a b c ax bx cx * (∑ x, signOf (s (.inr x)) * signOf (s (.inl (h.right x)))))| ≤
      BridgeRemainder.constant D * (m:ℝ)^2 * Truncation.mean μ t * Truncation.joint μ t t' :=
  BridgeExpansion.normalized_block_bound μ g h s H P hp m hm hn ht hsize

open MeasureTheory in
open scoped BigOperators in
open BlockLaw Pattern Selection CycleCoefficient in

theorem zero_field_cycle_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (g : CellTests.LinearCycle ι) (s : ι → Bool) (hp : Function.Injective g.predecessor)
    (hfix : ∀ q, g.predecessor q ≠ q) (hzero : ∀ q, g.field q = 0)
    {G C₀ C t : ℝ} (hLip : ∀ x y, |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ q, |g.b q| ≤ C₀*t ∧ |g.c q| ≤ C₀*t) :
    |(2 : ℝ)^Fintype.card ι * (CellTests.cycleNoiseLaw μ ι).real (g.positive ⁻¹' {s}) -
       (1 + ∑ q, signOf (s q) * signOf (s (g.predecessor q)) *
          kappa μ (g.a (g.predecessor q)) (g.a q) (g.b q) (g.c q))| ≤
      (12*C*Fintype.card ι*Truncation.mean μ t)^2*Real.exp (12*C*Fintype.card ι*Truncation.mean μ t) :=
  CycleFormula.zero_field_cycle μ hsym g s hp hfix hzero hLip hG ht hC hCG hGC hbc

open MeasureTheory in
open scoped BigOperators in
open BlockLaw Pattern Selection CycleCoefficient in

theorem zero_field_cycle_reversal {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (g : CellTests.LinearCycle ι) (s : ι → Bool) (hzero : ∀ q, g.field q = 0) :
    (CellTests.cycleNoiseLaw μ ι).real (g.positive ⁻¹' {s}) =
      (CellTests.cycleNoiseLaw μ ι).real (g.positive ⁻¹' {fun q => !(s q)}) :=
  CycleFormula.reversal μ hsym g s hzero

open MeasureTheory in
open scoped BigOperators in
open CellTests BlockLaw LocalMeans FieldLaw FieldResponse Truncation in

theorem field_change_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (g : LinearCycle ι) (s : ι → Bool)
    (d : ι) (θ : ℝ) (hp : Function.Injective g.predecessor)
    {G C₀ C t : ℝ} (hLip : ∀ x y, |cdf μ x - cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ i, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t)
    (hsmall : Real.exp (12*C*Fintype.card ι*mean μ t) ≤ 3/2) :
    |normalized μ (withField g d θ) s - normalized μ (withField g d 0) s| ≤ 3*G*|θ| :=
  FieldPerturbation.small_field_change μ hsym g s d θ hp hLip hG ht hC hCG hGC hbc hsmall

open MeasureTheory in
open scoped BigOperators in
open CellTests BlockLaw FieldLaw FieldResponse Truncation LocalMeans in

theorem field_phase_gap {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun r : ℝ => -r) μ μ)
    (g : LinearCycle ι) (d : ι) (θ : ℝ) (hp : Function.Injective g.predecessor)
    {G C₀ C t : ℝ} (hLip : ∀ x y, |cdf μ x - cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ i, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t) :
    |normalized μ (withField g d θ) (fun _ => true) - normalized μ (withField g d θ) (fun _ => false) -
      2*bias μ g d θ| ≤ 4*G*|θ| * (Real.exp (12*C*Fintype.card ι*mean μ t) - 1) :=
  FieldGap.phase_gap μ hsym g d θ hp hLip hG ht hC hCG hGC hbc

open MeasureTheory in
open scoped BigOperators in
open CellTests BlockLaw Truncation CandidateScales NonconstantBlock in

theorem block_gap (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {C₀ J r G t₁ : ℝ} (B : UniformWeights.Bounds μ C₀ J r G t₁)
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (hLip : ∀ x y, |LocalMeans.cdf μ x-LocalMeans.cdf μ y| ≤ G*|x-y|)
    (hJ : 0 < J) (hJG : J ≤ G) (hr : 0 < r) (hC₀ : 2 ≤ C₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
      {C : V → Type} [∀ v, Fintype (C v)] [∀ v, DecidableEq (C v)]
      (graph : SimpleGraph V) (g : (v : V) → LinearCycle (C v)) (d : (v : V) → C v)
      (h : Bridges (Sigma C) I) (v₀ : V) (co : Coefficients) {t s : ℝ}
      (_ : ScalarLayout.Layout graph g d h v₀ co C₀ t s)
      (m : ℕ), 1 ≤ m → Fintype.card (Sigma C) ≤ m → Fintype.card I ≤ m →
      0 < s → s ≤ t → t ≤ t₁ → ∀ {c₁ dν lam : ℝ},
      c₁ ≤ ScalarBlock.low C₀ J r*J/(250*G*(max 1 (C₀*G))^2) → 0 < dν → dν ≤ (ScalarBlock.low C₀ J r)^2/2 →
      joint μ t s ≤ c₁*mean μ t → (m:ℝ)^2*mean μ t ≤ η →
      0 ≤ lam → 7/5*CandidateScales.interaction μ co ≤ FieldResponse.bias μ (g v₀) (d v₀) lam →
      FieldResponse.bias μ (g v₀) (d v₀) lam ≤ 13/5*CandidateScales.interaction μ co →
      let F := fieldCycles g d (-lam)
      let p := BlockModes.mass μ F h
      let δ := dν*mean μ t*mean μ s
      ∀ mode, (∀ u, p u ≤ p mode) → LinearDecoding.correct graph d mode ∧
        ∀ u, ¬ LinearDecoding.correct graph d u →
          p u ≤ p mode-2*δ/2^Fintype.card (Sigma C ⊕ I) ∧ p u ≤ (1-δ)*p mode :=
  ScalarBlock.gap μ B hsym hLip hJ hJG hr hC₀

open SingleSchedule Reduction DecoderBits DecoderFaces RadialCorrectness Preprocessing in
open Specification OraclePrograms GraphShape GridEdgeListProducer MeasureTheory FaceCost in
open scoped DictPrimitives in

theorem radial_one_call_reduction (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (F : Constants) (C k : ℕ),∀ g : Graph,
      let p:=prepare F g.raw
      let Q:=semantic F g
      p.val.1=List.ofFn Q.centres ∧ Function.Injective Q.centres ∧
      GenericPosition.general (Finset.univ.image Q.centres) ∧
      width p.val+p.cost≤C*(bits g+1)^k ∧
      ∀ oracle : Oracle,RadialHardness.ModalReply ν Q (oracle p.val.1) →
        let prog:=reduction F g.raw
        calls oracle prog=1 ∧ Original.maximum g.raw (evaluate oracle prog).val.toFinset ∧
        (evaluate oracle prog).cost≤C*(bits g+1)^k :=
  RadialHardness.radial_one_call_reduction ν hm pos upper radial density tail

open MeasureTheory ProbabilityTheory in
open scoped BigOperators InnerProductSpace in
open GridEdgeListProducer GridSparseLabels SingleConstruction Enumerated CandidateTemplate in
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder StandaloneConstruction in

theorem local_disks {raw : List Arc} (A : Template raw) {cap : ℕ} {R τ : ℚ} (_hR : 1 ≤ R) (ht : 0 < τ) (one : τ < 1)
    (x : Site raw cap → ℂ) (b : Block cap) (q : Cells A.D)
    (nonlarge : ∀ i, ‖x ((chart A b q).vertex i)‖ ≤ R) :
    let W := DisksRational.world A cap R τ x
    let S := Finset.univ.filter (fun i => ‖x i‖ ≤ R)
    let o := LatticePacking.centre (cell A b q).pos
    let v := (chart A b q).vertex
    (∀ a₁ a₂ a₃ : Fin 4, a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → ∀ (z : Point) (R₂ : ℝ),
      LocalCircumdisk.sqdist (W (v a₁)) z = R₂ → LocalCircumdisk.sqdist (W (v a₂)) z = R₂ →
      LocalCircumdisk.sqdist (W (v a₃)) z = R₂ →
      ∀ y, LocalCircumdisk.sqdist y z ≤ R₂ → LocalCircumdisk.sqdist y o < (11/10:ℝ)^2) ∧
    (incircle (W (v 0)) (W (v 1)) (W (v 2)) (W (v 3)) ≠ 0 →
      (∀ diag side, labelledFace v diag side ∈ labelledTriangles W S ↔
        diag = StandaloneDisks.selected (cell A b q) (fun i => W (v i))) ∧
      (∀ side, labelledFace v (StandaloneDisks.selected (cell A b q) (fun i => W (v i))) side ∉
          labelledTriangles W Finset.univ →
        ∃ i, (R:ℝ) < ‖x i‖ ∧ LocalCircumdisk.sqdist (W i) o < (11/10:ℝ)^2)) :=
  DisksRational.rational_local_disks A _hR ht one x b q nonlarge

open MeasureTheory ProbabilityTheory in
open scoped BigOperators InnerProductSpace in
open GridEdgeListProducer GridSparseLabels SingleConstruction Enumerated CandidateTemplate in
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder in

theorem local_disks_dyadic {raw : List Arc} (A : Template raw) {cap s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1) (x : StandaloneConstruction.Site raw cap → ℂ)
    (b : Block cap) (q : Cells A.D) (nonlarge : ∀ i, ‖x ((chart A b q).vertex i)‖ ≤ (2:ℝ)^s) :
    let W := StandaloneConstruction.world A cap s τ x
    let S := Finset.univ.filter (fun i => ‖x i‖ ≤ (2:ℝ)^s)
    let o := LatticePacking.centre (cell A b q).pos
    let v := (chart A b q).vertex
    (∀ a₁ a₂ a₃ : Fin 4, a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → ∀ (z : Point) (R₂ : ℝ),
      LocalCircumdisk.sqdist (W (v a₁)) z = R₂ → LocalCircumdisk.sqdist (W (v a₂)) z = R₂ →
      LocalCircumdisk.sqdist (W (v a₃)) z = R₂ →
      ∀ y, LocalCircumdisk.sqdist y z ≤ R₂ → LocalCircumdisk.sqdist y o < (11/10:ℝ)^2) ∧
    (incircle (W (v 0)) (W (v 1)) (W (v 2)) (W (v 3)) ≠ 0 →
      (∀ diag side, labelledFace v diag side ∈ labelledTriangles W S ↔
        diag = StandaloneDisks.selected (cell A b q) (fun i => W (v i))) ∧
      (∀ side, labelledFace v (StandaloneDisks.selected (cell A b q) (fun i => W (v i))) side ∉
          labelledTriangles W Finset.univ →
        ∃ i, (2:ℝ)^s < ‖x i‖ ∧ LocalCircumdisk.sqdist (W i) o < (11/10:ℝ)^2)) :=
  StandaloneConstruction.construction_local_disks A ht one x b q nonlarge

open MeasureTheory ProbabilityTheory in
open scoped BigOperators InnerProductSpace in
open GridEdgeListProducer GridSparseLabels SingleConstruction GeomTable GeomTemplate in
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder in

theorem local_disks_repeated {raw : List Arc} (A : Template raw) {code s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1) (x : StandaloneAmplified.Site raw code → ℂ)
    (b : Block code) (q : Cells A.D) (nonlarge : ∀ i, ‖x ((chart A b q).vertex i)‖ ≤ (2:ℝ)^s) :
    let W := StandaloneAmplified.world A code s τ x
    let S := Finset.univ.filter (fun i => ‖x i‖ ≤ (2:ℝ)^s)
    let o := LatticePacking.centre (cell A b q).pos
    let v := (chart A b q).vertex
    (∀ a₁ a₂ a₃ : Fin 4, a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → ∀ (z : Point) (R₂ : ℝ),
      LocalCircumdisk.sqdist (W (v a₁)) z = R₂ → LocalCircumdisk.sqdist (W (v a₂)) z = R₂ →
      LocalCircumdisk.sqdist (W (v a₃)) z = R₂ →
      ∀ y, LocalCircumdisk.sqdist y z ≤ R₂ → LocalCircumdisk.sqdist y o < (11/10:ℝ)^2) ∧
    (incircle (W (v 0)) (W (v 1)) (W (v 2)) (W (v 3)) ≠ 0 →
      (∀ diag side, labelledFace v diag side ∈ labelledTriangles W S ↔
        diag = StandaloneDisks.selected (cell A b q) (fun i => W (v i))) ∧
      (∀ side, labelledFace v (StandaloneDisks.selected (cell A b q) (fun i => W (v i))) side ∉
          labelledTriangles W Finset.univ →
        ∃ i, (2:ℝ)^s < ‖x i‖ ∧ LocalCircumdisk.sqdist (W i) o < (11/10:ℝ)^2)) :=
  StandaloneAmplified.repeated_local_disks A ht one x b q nonlarge

open MeasureTheory ProbabilityTheory in
open scoped BigOperators InnerProductSpace in
open GridEdgeListProducer GridSparseLabels SingleConstruction Enumerated CandidateTemplate in
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder StandaloneConstruction in

theorem block_product_bound {raw : List Arc} (A : Template raw) {cap : ℕ} {R τ : ℚ} (_hR : 1 ≤ R) (ht : 0 < τ) (one : τ < 1)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (T : Finset (Finset (Site raw cap))) (I : Finset (Site raw cap)) :
    let ρ := Measure.pi (fun _ : Site raw cap => ν)
    let event := {x | DisksRational.output A cap R τ x = T ∧ x ∉ nearTie A cap τ ∧ ∀ i, (i ∈ I ↔ (R:ℝ) < ‖x i‖)}
    ρ.real event ≤ (16 * ν.real {z : ℂ | (R:ℝ) < ‖z‖}) ^ I.card *
        ((∏ b ∈ Finset.univ.filter (fun b => unread A T I b = 0),
            ρ.real (signs A cap b ⁻¹' {readSigns A T b})) *
          ∏ b ∈ Finset.univ.filter (fun b => 0 < unread A T I b),
            StandaloneLayout.peak ρ (signs A cap) b) ∧
      (event.Nonempty → (Finset.univ.filter (fun b => 0 < unread A T I b)).card ≤ 2 * I.card) :=
  DisksRational.rational_block_product_bound A _hR ht one ν μ law T I

open MeasureTheory ProbabilityTheory in
open scoped BigOperators InnerProductSpace in
open GridEdgeListProducer GridSparseLabels SingleConstruction Enumerated CandidateTemplate in
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder in

theorem block_product_bound_dyadic {raw : List Arc} (A : Template raw) {cap s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (T : Finset (Finset (StandaloneConstruction.Site raw cap))) (I : Finset (StandaloneConstruction.Site raw cap)) :
    let ρ := Measure.pi (fun _ : StandaloneConstruction.Site raw cap => ν)
    let event := {x | StandaloneConstruction.output A cap s τ x = T ∧ x ∉ StandaloneConstruction.nearTie A cap τ ∧ ∀ i, (i ∈ I ↔ (2:ℝ)^s < ‖x i‖)}
    ρ.real event ≤ (16 * ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}) ^ I.card *
        ((∏ b ∈ Finset.univ.filter (fun b => StandaloneConstruction.unread A T I b = 0),
            ρ.real (StandaloneConstruction.signs A cap b ⁻¹' {StandaloneConstruction.readSigns A T b})) *
          ∏ b ∈ Finset.univ.filter (fun b => 0 < StandaloneConstruction.unread A T I b),
            StandaloneLayout.peak ρ (StandaloneConstruction.signs A cap) b) ∧
      (event.Nonempty → (Finset.univ.filter (fun b => 0 < StandaloneConstruction.unread A T I b)).card ≤ 2 * I.card) :=
  StandaloneConstruction.construction_block_product_bound A ht one ν μ law T I

open MeasureTheory ProbabilityTheory in
open scoped BigOperators InnerProductSpace in
open GridEdgeListProducer GridSparseLabels SingleConstruction GeomTable GeomTemplate in
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder in

theorem block_product_bound_repeated {raw : List Arc} (A : Template raw) {code s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (T : Finset (Finset (StandaloneAmplified.Site raw code))) (I : Finset (StandaloneAmplified.Site raw code)) :
    let ρ := Measure.pi (fun _ : StandaloneAmplified.Site raw code => ν)
    let event := {x | StandaloneAmplified.output A code s τ x = T ∧ x ∉ StandaloneAmplified.nearTie A code τ ∧ ∀ i, (i ∈ I ↔ (2:ℝ)^s < ‖x i‖)}
    ρ.real event ≤ (16 * ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}) ^ I.card *
        ((∏ b ∈ Finset.univ.filter (fun b => StandaloneAmplified.unread A T I b = 0),
            ρ.real (StandaloneAmplified.signs A code b ⁻¹' {StandaloneAmplified.readSigns A T b})) *
          ∏ b ∈ Finset.univ.filter (fun b => 0 < StandaloneAmplified.unread A T I b),
            StandaloneLayout.peak ρ (StandaloneAmplified.signs A code) b) ∧
      (event.Nonempty → (Finset.univ.filter (fun b => 0 < StandaloneAmplified.unread A T I b)).card ≤ 2 * I.card) :=
  StandaloneAmplified.repeated_block_product_bound A ht one ν μ law T I

open MeasureTheory ProbabilityTheory in
open scoped BigOperators in
open LatticePacking ReadDecoder in

theorem block_product_bound_layout {ι : Type*} {X : Type*} {B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype B] [DecidableEq B] [MeasurableSpace X] {Q : B → Type*} [∀ b, Fintype (Q b)] (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (L : Set X)
    (hL : MeasurableSet L)
    (f : ∀ b, (ι → X) → Q b → Bool) (hf : ∀ b, Measurable (f b))
    (ind : iIndepFun f (Measure.pi (fun _ : ι => μ)))
    (support : ∀ b, Q b → Finset ι)
    (depends : ∀ b j (x y : ι → X), (∀ i ∈ support b j, x i = y i) → f b x j = f b y j)
    (small : ∀ i, (ObservationMask.sources support i).card ≤ 2)
    (oneBlock : ∀ i, ∀ c ∈ ObservationMask.sources support i,
      ∀ e ∈ ObservationMask.sources support i, c.1 = e.1)
    (loc : Sigma Q → Grid) (injective : Function.Injective loc)
    (apart : ∀ c e : Sigma Q, c.1 ≠ e.1 → 16 ≤ sqdist (centre (loc c)) (centre (loc e)))
    (position : (ι → X) → ι → Point)
    (faces : (ι → X) → Finset (Finset ι)) (vertices : ∀ b, Q b → Fin 4 → ι)
    (signAC : ∀ b, Q b → Bool) (N : Set (ι → X))
    (correct_read : ∀ x ∉ N, ∀ b j, (∀ i ∈ support b j, x i ∉ L) → ∀ z,
      cellSign (faceTable (faces x) (vertices b) (signAC b) j) = some z → f b x j = z)
    (lost : ∀ x ∉ N, ∀ b j, (∀ i ∈ support b j, x i ∉ L) →
      cellSign (faceTable (faces x) (vertices b) (signAC b) j) = none →
      ∃ i, x i ∈ L ∧ reaches (position x i) (loc ⟨b,j⟩))
    (T : Finset (Finset ι)) (I : Finset ι) :
    let ρ := Measure.pi (fun _ : ι => μ)
    let seen := fun b j => cellSign (faceTable T (vertices b) (signAC b) j)
    let k := fun b => (ObservationMask.missing I support seen b).card
    let sT := ObservationMask.value seen
    ρ.real {x | faces x = T ∧ x ∉ N ∧ ∀ i, (i ∈ I ↔ x i ∈ L)} ≤
      (16 * μ.real L) ^ I.card *
        ((∏ b ∈ Finset.univ.filter (fun b => k b = 0), ρ.real (f b ⁻¹' {sT b})) *
          ∏ b ∈ Finset.univ.filter (fun b => 0 < k b), StandaloneLayout.peak ρ f b) ∧
    ({x | faces x = T ∧ x ∉ N ∧ ∀ i, (i ∈ I ↔ x i ∈ L)}.Nonempty →
      (Finset.univ.filter (fun b => 0 < k b)).card ≤ 2 * I.card) :=
  StandaloneLayout.block_product μ x₀ L hL f hf ind support depends small oneBlock loc injective
    apart position faces vertices signAC N correct_read lost T I

open MeasureTheory ProbabilityTheory in
open scoped BigOperators InnerProductSpace in
open GridEdgeListProducer GridSparseLabels SingleConstruction in

theorem failure_bound (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ F : SingleSchedule.Constants, ∀ g : GraphShape.Graph, g.raw ≠ [] →
      let A := GraphShape.template g
      let Q := Specification.semantic F g
      let cap := SingleSchedule.bound F g.raw
      let s := SingleSchedule.index F g.raw
      let τ : ℝ := SingleSchedule.tolerance F A
      let β : ℝ := SingleSchedule.beta F g.raw
      let Lg : ℝ := F.density
      let M : ℝ := SingleSchedule.count A cap
      let n : ℝ := Q.n
      let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
      let Pstar := ∏ b, StandaloneLayout.peak
        (Measure.pi (fun _ : StandaloneConstruction.Site g.raw cap => ν))
        (StandaloneConstruction.signs A cap) b
      let pbar := fun T : Reduction.Faces Q.n =>
        (Measure.pi (fun _ : Fin Q.n => ν)).real (Reduction.observed Q.centres ⁻¹' {T})
      (∀ T, ¬ Original.maximum g.raw (Q.decode T) →
        pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ 1 * Pstar + 2 * Lg * M * τ) ∧
      (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) :=
  StandaloneEveryGraph.failure_bound_every_graph ν hm pos upper radial density tail

open MeasureTheory ProbabilityTheory in
open scoped BigOperators InnerProductSpace in
open GridEdgeListProducer GridSparseLabels SingleConstruction in

theorem repeated_failure_bound (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ F : SingleSchedule.Constants, ∀ (k : ℕ) (g : GraphShape.Graph), g.raw ≠ [] →
      let A := GraphShape.template g
      let r := (RepeatedCorrect.parameters F k g).reps
      let c := RepeatedSchedule.target (RepeatedCorrect.parameters F k g).h
      let code := RepeatedCorrect.code F k g
      let Q := RepeatedCorrect.semantic F k g
      let s := ProbSchedule.index F g.raw code
      let τ : ℝ := ProbSchedule.tolerance F A code c
      let β : ℝ := SingleSchedule.beta F g.raw
      let Lg : ℝ := F.density
      let M : ℝ := GeomSize.count A code
      let n : ℝ := Q.n
      let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
      let Pstar := ∏ b, StandaloneLayout.peak
        (Measure.pi (fun _ : StandaloneAmplified.Site g.raw code => ν))
        (StandaloneAmplified.signs A code) b
      let pbar := fun T : Reduction.Faces Q.n =>
        (Measure.pi (fun _ : Fin Q.n => ν)).real (Reduction.observed Q.centres ⁻¹' {T})
      1 ≤ r ∧
      (∀ T, ¬ Original.maximum g.raw (Q.decode T) →
        pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ r * Pstar + 2 * Lg * M * τ) ∧
      (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) :=
  StandaloneEveryGraph.repeated_failure_bound_every_graph ν hm pos upper radial density tail

open MeasureTheory ProbabilityTheory in
open scoped BigOperators InnerProductSpace in
open GridEdgeListProducer GridSparseLabels SingleConstruction GeomTable GeomTemplate in
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder StandaloneAmplified in

theorem failure_bound_any_copies {raw : List Arc} (A : Template raw) (F : SingleSchedule.Constants) (r : ℕ) (c : ℚ)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : SingleSchedule.Valid F ν μ)
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν ≪ volume)
    (deg : Degree raw) (sim : Simple raw) (v : Fin (names raw).length)
    (hr : 1 ≤ r) (hc : 0 < c) (hc1 : c ≤ 1) :
    let code := key (SingleSchedule.bound F raw) r
    let Q := ProbSemantic.geometric F A code c
    let s := ProbSchedule.index F raw code
    let τ : ℝ := ProbSchedule.tolerance F A code c
    let β : ℝ := SingleSchedule.beta F raw
    let Lg : ℝ := F.density
    let M : ℝ := GeomSize.count A code
    let n : ℝ := Q.n
    let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
    let Pstar := ∏ b, StandaloneLayout.peak (Measure.pi (fun _ : Site raw code => ν)) (signs A code) b
    let pbar := fun T : Reduction.Faces Q.n =>
      (Measure.pi (fun _ : Fin Q.n => ν)).real (Reduction.observed Q.centres ⁻¹' {T})
    (∀ T, ¬ Original.maximum raw (Q.decode T) →
      pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ r * Pstar + 2 * Lg * M * τ) ∧
    (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) :=
  StandaloneAmplifiedFailure.repeated_failure_bound A F r c ν μ V law tail ac deg sim v hr hc hc1

open MeasureTheory ProbabilityTheory in
open scoped BigOperators InnerProductSpace in
open GridEdgeListProducer GridSparseLabels SingleConstruction Enumerated CandidateTemplate in
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder StandaloneConstruction in

theorem failure_bound_general {raw : List Arc} (A : Template raw) (cap s : ℕ) {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ) (ac : ν ≪ volume)
    {Lg : ℝ} (hLg : 0 ≤ Lg) (dom : μ ≤ ENNReal.ofReal Lg • volume) (sim : Simple raw)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (K : Finset (Block cap))
    (gap : ∀ a ∈ K, ∀ z,
      ¬ LinearDecoding.correct (GridForest.graph (encoded raw)) (marked A.D A.contacts) z →
      (Measure.pi (fun _ : Site raw cap => ν)).real (signs A cap a ⁻¹' {z}) ≤
        (1 - β) * StandaloneLayout.peak (Measure.pi (fun _ : Site raw cap => ν)) (signs A cap) a) :
    let M : ℝ := SingleSchedule.count A cap
    let n : ℝ := (Enumerated.sites raw cap).length
    let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
    let Pstar := ∏ b, StandaloneLayout.peak (Measure.pi (fun _ : Site raw cap => ν)) (signs A cap) b
    let pbar := fun T : Finset (Finset (Site raw cap)) =>
      (Measure.pi (fun _ : Site raw cap => ν)).real (Reduction.observed
        (fun i => GenericCentres.rescale (SingleGuard.sigma raw cap s τ)
          (SingleGuard.cent A cap s τ i)) ⁻¹' {T})
    (∀ T, ¬ Original.maximum raw
        (SingleConcreteChart.answer A (List.finRange (table cap).length) T) →
      pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ K.card * Pstar + 2 * Lg * M * τ) ∧
    (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) :=
  StandaloneFailureBound.general_failure_bound A cap s ht one ν μ law ac hLg dom sim hβ hβ' K gap

open MeasureTheory ProbabilityTheory in
open scoped BigOperators InnerProductSpace in
open GridEdgeListProducer GridSparseLabels SingleConstruction GeomTable GeomTemplate in
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder StandaloneAmplified in

theorem failure_bound_general_copies {raw : List Arc} (A : Template raw) (code s : ℕ) {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ) (ac : ν ≪ volume)
    {Lg : ℝ} (hLg : 0 ≤ Lg) (dom : μ ≤ ENNReal.ofReal Lg • volume) (sim : Simple raw)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (K : Finset (Block code))
    (gap : ∀ a ∈ K, ∀ z,
      ¬ LinearDecoding.correct (GridForest.graph (encoded raw)) (marked A.D A.contacts) z →
      (Measure.pi (fun _ : Site raw code => ν)).real (signs A code a ⁻¹' {z}) ≤
        (1 - β) * StandaloneLayout.peak (Measure.pi (fun _ : Site raw code => ν)) (signs A code) a) :
    let M : ℝ := GeomSize.count A code
    let n : ℝ := (GeomTable.sites raw code).length
    let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
    let Pstar := ∏ b, StandaloneLayout.peak (Measure.pi (fun _ : Site raw code => ν)) (signs A code) b
    let pbar := fun T : Finset (Finset (Site raw code)) =>
      (Measure.pi (fun _ : Site raw code => ν)).real (Reduction.observed
        (fun i => GenericCentres.rescale (RepeatedGuard.sigma raw code s τ)
          (RepeatedGuard.cent A code s τ i)) ⁻¹' {T})
    (∀ T, ¬ Original.maximum raw
        (RepeatedConcreteChart.answer A (List.finRange (GeomTable.table code).length) T) →
      pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ K.card * Pstar + 2 * Lg * M * τ) ∧
    (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) :=
  StandaloneAmplifiedFailure.general_failure_bound A code s ht one ν μ law ac hLg dom sim hβ hβ' K
    gap

open MeasureTheory ProbabilityTheory in
open scoped BigOperators in
open LatticePacking ReadDecoder FaceTransfer in

theorem failure_upper_bound_layout {ι : Type*} {X : Type*} {B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype B] [DecidableEq B] [MeasurableSpace X] {V : Type*} [Fintype V] [DecidableEq V]
    {C : B → V → Type*} {E : B → Type*} [∀ b v, Fintype (C b v)] [∀ b, Fintype (E b)] (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (L : Set X)
    (hL : MeasurableSet L) (G : SimpleGraph V) [DecidableRel G.Adj] (order : List B)
    (d : ∀ b v, C b v)
    (f : ∀ b, (ι → X) → Cell C E b → Bool) (hf : ∀ b, Measurable (f b))
    (ind : iIndepFun f (Measure.pi (fun _ : ι => μ)))
    {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/2) (K : Finset B) (listed : ∀ b ∈ K, b ∈ order)
    (gap : ∀ b ∈ K, ∀ s, ¬ LinearDecoding.correct G (d b) s →
      (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {s}) ≤
        (1-β) * StandaloneLayout.peak (Measure.pi (fun _ : ι => μ)) f b)
    (support : ∀ b, Cell C E b → Finset ι)
    (depends : ∀ b j (x y : ι → X), (∀ i ∈ support b j, x i = y i) → f b x j = f b y j)
    (small : ∀ i, (ObservationMask.sources support i).card ≤ 2)
    (oneBlock : ∀ i, ∀ c ∈ ObservationMask.sources support i,
      ∀ e ∈ ObservationMask.sources support i, c.1 = e.1)
    (loc : Sigma (Cell C E) → Grid) (injective : Function.Injective loc)
    (apart : ∀ c e : Sigma (Cell C E), c.1 ≠ e.1 → 16 ≤ sqdist (centre (loc c)) (centre (loc e)))
    (position : (ι → X) → ι → Point)
    (faces : (ι → X) → Finset (Finset ι)) (vertices : ∀ b, Cell C E b → Fin 4 → ι)
    (signAC : ∀ b, Cell C E b → Bool) (N : Set (ι → X))
    (correct_read : ∀ x ∉ N, ∀ b j, (∀ i ∈ support b j, x i ∉ L) → ∀ z,
      cellSign (faceTable (faces x) (vertices b) (signAC b) j) = some z → f b x j = z)
    (lost : ∀ x ∉ N, ∀ b j, (∀ i ∈ support b j, x i ∉ L) →
      cellSign (faceTable (faces x) (vertices b) (signAC b) j) = none →
      ∃ i, x i ∈ L ∧ reaches (position x i) (loc ⟨b,j⟩))
    (T : Finset (Finset ι))
    (failed : ¬ Score.MaximumIndependent G (decodeFaces T G order d vertices signAC)) :
    let ρ := Measure.pi (fun _ : ι => μ)
    ρ.real (faces ⁻¹' {T}) ≤
      Real.exp (64 * Fintype.card ι * μ.real L) * (1-β) ^ K.card * (∏ b, StandaloneLayout.peak ρ f b) + ρ.real N :=
  StandaloneLayout.failure_upper μ x₀ L hL G order d f hf ind hb hb' K listed gap support depends
    small oneBlock loc injective apart position faces vertices signAC N correct_read lost T failed

open MeasureTheory ProbabilityTheory in
open scoped BigOperators in
open LatticePacking ReadDecoder FaceTransfer in

theorem failure_lower_bound_layout {ι : Type*} {X : Type*} {B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype B] [MeasurableSpace X] {Q : B → Type*} [∀ b, Fintype (Q b)] {Y : Type*} [Inhabited Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (L : Set X) (hL : MeasurableSet L)
    (f : ∀ b, (ι → X) → Q b → Bool) (hf : ∀ b, Measurable (f b))
    (ind : iIndepFun f (Measure.pi (fun _ : ι => μ)))
    (support : ∀ b, Q b → Finset ι)
    (depends : ∀ b j (x y : ι → X), (∀ i ∈ support b j, x i = y i) → f b x j = f b y j)
    (small : ∀ i, (ObservationMask.sources support i).card ≤ 2)
    (faces : (ι → X) → Y) (N : Set (ι → X))
    (stable : ∀ x y, x ∉ N → y ∉ N → (∀ i, x i ∉ L) → (∀ i, y i ∉ L) →
      (∀ b, f b x = f b y) → faces x = faces y) :
    let ρ := Measure.pi (fun _ : ι => μ)
    ∃ T, (1 - 4 * Fintype.card ι * μ.real L) * (∏ b, StandaloneLayout.peak ρ f b) - ρ.real N ≤
      ρ.real (faces ⁻¹' {T}) :=
  StandaloneLayout.failure_lower μ x₀ L hL f hf ind support depends small faces N stable

open MeasureTheory Filter MomentResponse MomentWeights Probability DyadicScales WeightInstances in
open OrthogonalVisibility CandidateDecoding ConstantDecoding DecisionCell CellTests in

theorem one_block_certified (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0≤g x) (cap : ∀ x, g x≤G)
    (hlaw : μ=volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ) (V : Integrable (fun y : ℝ => y^2) μ)
    (k : ℚ) (lk : 14/5*(∫ u,g u ∂μ)*(∫ y : ℝ,y^2 ∂μ)<(k:ℝ))
    (uk : (k:ℝ)<26/5*(∫ u,g u ∂μ)*(∫ y : ℝ,y^2 ∂μ)) :
    ∃ (K : ℕ) (dν : ℚ), 3≤K ∧ 0<dν ∧
    ∀ (m ℓ : ℕ), 1≤m → 1≤ℓ → (m:ℝ)≤2^ℓ →
    ∀ {n e : ℕ} (D : Bars n e) (H : GridCellContactModel.Contacts D) (graph : SimpleGraph (Fin n)),
    Incidence graph D.low D.high → Fin n →
    Fintype.card (Sigma (Id D))≤m → e≤m →
    ∀ a₀ : ℚ, 0<a₀ → (a₀:ℝ)≤Truncation.mean μ 1 →
      let x := scale (K*ℓ)
      Certified μ graph (cycle D x) (marked D H) (bridges D H x)
        ((k:ℝ)*x^2) ((dν:ℝ)*((a₀:ℝ)*x)^2) :=
  OneBlock.one_block_certified μ gm h0 cap hlaw symm V k lk uk

open MeasureTheory ProbabilityTheory NormalCDF Probability OrthogonalVisibility ConstantDecoding in
open CandidateDecoding DyadicScales in
open scoped ENNReal in

theorem gaussian_one_block_certified :
    ∃ (K : ℕ) (d : ℚ), 3≤K ∧ 0<d ∧
    ∀ (m ℓ : ℕ), 1≤m → 1≤ℓ → (m:ℝ)≤2^ℓ →
    ∀ {n e : ℕ} (D : Bars n e) (H : GridCellContactModel.Contacts D) (graph : SimpleGraph (Fin n)),
    Incidence graph D.low D.high → Fin n → Fintype.card (Sigma (Id D))≤m → e≤m →
    ∀ a : ℚ, 0<a → (a:ℝ)≤Truncation.mean SingleGaussian.μ 1 →
      let x := scale (K*ℓ)
      Certified SingleGaussian.μ graph (cycle D x) (marked D H) (bridges D H x)
        (x^2) ((d:ℝ)*((a:ℝ)*x)^2) :=
  SingleGaussian.one_block

open MeasureTheory ProbabilityTheory NormalCDF Probability OrthogonalVisibility ConstantDecoding in
open CandidateDecoding DyadicScales in
open scoped ENNReal in

theorem gaussian_squared_density_integral : (∫ x,SingleGaussian.g x ∂SingleGaussian.μ)=1/(2*Real.sqrt Real.pi) :=
  SingleGaussian.squaredensity

open MeasureTheory ProbabilityTheory NormalCDF Probability OrthogonalVisibility ConstantDecoding in
open CandidateDecoding DyadicScales in
open scoped ENNReal in

theorem gaussian_second_moment : (∫ x : ℝ,x^2 ∂SingleGaussian.μ)=1 :=
  SingleGaussian.second

open MeasureTheory ClassesNative HardnessCore HardnessSearch in
open Relative (fraction) in

theorem radial_constant_factor_search_np_hard (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {c : ℝ} (hc : 0<c) (lc : c≤1)
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) : SearchHard (Search ν (fun _=>c)) :=
  HardnessTheorems.constant_factor_search_np_hard ν hm pos upper radial density tail hc lc hard

open MeasureTheory ClassesNative MachineModel OneCallDecision Relative SingleSchedule EllipticLaw in
open DeterministicClass DeterministicSolver in

theorem radial_inapproximable_unless_p_eq_np (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (hard : NativeHard basis yes)
    (separate : NativeNP≠NativeP) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p → ¬Approximates ν (fun _=>c) p) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p → ¬Approximates ν (fraction ε) p) ∧ ¬DeterministicTheorems.Scheme ν :=
  DeterministicTheorems.radial_unless_p_eq_np ν hm pos upper radial density tail hard separate

open MeasureTheory ClassesNative MachineModel OneCallDecision Relative SingleSchedule EllipticLaw in
open DeterministicClass DeterministicSolver in

theorem radial_scheme_implies_p_eq_np (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (hard : NativeHard basis yes)
    (scheme : DeterministicTheorems.Scheme ν) : NativeNP=NativeP :=
  DeterministicTheorems.scheme_np_eq_p_radial ν hm pos upper radial density tail hard scheme

open MeasureTheory ClassesNative Classes MachineModel ClassesEncoding OneCallDecision FairCoins in
open Relative WordMachine WordKernel SingleSchedule ReplyMachine TMTable in

theorem radial_randomized_factor_implies_np_eq_rp (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {c : ℝ} (hc : 0<c) (lc : c≤1)
    (p : Coded.Algorithm) (approx : RandomizedGuarantee.Guarantee ν (fun _=>c) p)
    (hard : NativeHard basis yes) : NativeNP=NativeRP :=
  RandomizedCollapse.constant_np_eq_rp ν hm pos upper radial density tail hc lc p approx hard

open MeasureTheory ProbabilityTheory WordMachine TMCall LayoutCode GridTheorem SiteFractions in
open LinePath LineProposition LineRandomVariables SortedGaussianPath LineSortingBits LineMachine in

theorem sorted_means_half_approximation : ∃ C k : ℕ, ∀ {n : ℕ} [NeZero n] (d : Fin n → ℚ),
    let w:=enc (List.ofFn d)
    let ρ:=permutation d
    let m:=fun i=>(d i:ℝ)
    Halted LineTheorem.routine w (C*(w.length+1)^k) (enc (edgeRows ρ)) ∧ w.length≤10*meansWidth d ∧
    Monotone (d ∘ ρ) ∧ (solve (records d)).2≤n*(n.log2+1) ∧
    (2≤n → ∀ v : NNReal, v≠0 →
      let pstar:=Finset.univ.sup' Finset.univ_nonempty (fun π=>probability m v π)
      pstar/2≤probability m v ρ ∧ (n=4 → probability m v ρ=pstar) ∧
      (∀ a, SymmetricAt m a → probability m v ρ=pstar)) :=
  LineTheorem.sorted_means_half_approximation

open MeasureTheory ProbabilityTheory WordMachine TMCall LayoutCode GridTheorem SiteFractions in
open LinePath LineProposition LineRandomVariables SortedGaussianPath LineSortingBits LineMachine in

theorem sorted_means_half_approximation_sites : ∃ C k : ℕ, ∀ {n : ℕ} [NeZero n] (d : Fin n → ℚ),
    let w:=enc (List.ofFn d)
    ∃ out : List (ℕ × ℕ), Halted LineTheorem.routine w (C*(w.length+1)^k) (enc out) ∧
      out=edgeRows (permutation d) ∧ w.length≤10*meansWidth d ∧
      (solve (records d)).2≤n*(n.log2+1) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Fin n → Ω → ℝ) (v : NNReal),
        2≤n → v≠0 → (∀ i, HasLaw (X i) (gaussianReal (d i) v) P) → iIndepFun X P →
        let p:=fun e : List (ℕ × ℕ)=>P.real {ω | hasEdges e (fun i=>X i ω)}
        let pstar:=Finset.univ.sup' Finset.univ_nonempty (fun π : Equiv.Perm (Fin n)=>p (edgeRows π))
        pstar/2≤p out ∧ (n=4 → p out=pstar) ∧
        (∀ a, SymmetricAt (fun i=>(d i:ℝ)) a → p out=pstar) :=
  LineTheorem.sorted_means_half_approximation_sites

open LineDensity LinePath LineExact MeasureTheory in

theorem sorted_order_half_approximation {n} (hn : 2≤n) (d : Vector n) {v : NNReal} (hv : v≠0)
    (ρ : Equiv.Perm (Fin n)) (sorted : Monotone (d ∘ ρ)) (π : Equiv.Perm (Fin n)) :
    probability d v π/2 ≤ probability d v ρ :=
  LineProposition.approximation hn d hv ρ sorted π

open LineDensity LinePath LineExact MeasureTheory in

theorem sorted_order_optimal_symmetric_means {n} (hn : 2≤n) (d : Vector n) {v : NNReal} (hv : v≠0)
    (ρ : Equiv.Perm (Fin n)) (sorted : Monotone (d ∘ ρ)) {a : ℝ} (h : LineProposition.SymmetricAt d a) (π : Equiv.Perm (Fin n)) :
    probability d v π ≤ probability d v ρ :=
  LineProposition.symmetric_optimal hn d hv ρ sorted h π

open LineDensity LinePath LineExact MeasureTheory in

theorem sorted_order_optimal_four_sites (d : Vector 4) {v : NNReal} (hv : v≠0)
    (ρ : Equiv.Perm (Fin 4)) (sorted : Monotone (d ∘ ρ)) (π : Equiv.Perm (Fin 4)) :
    probability d v π ≤ probability d v ρ :=
  LineProposition.four_optimal d hv ρ sorted π

open MeasureTheory ClassesNative HardnessCore HardnessSearch in
open Relative (fraction) in

theorem elliptic_mode_and_factor_search_np_hard (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (rot : EllipticLaw.RotationInvariant ν)
    {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ} (cap : ∀ x,f x≤G)
    (pdf : EllipticLaw.projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm))
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (ModeSearch (ν.map M)) ∧
    (∀ c : ℝ, 0<c → c≤1 → SearchHard (Search (ν.map M) (fun _=>c))) ∧
    (∀ ε : ℝ, 0<ε → ε<1 → SearchHard (Search (ν.map M) (fraction ε))) :=
  HardnessTheorems.elliptic_mode_search_np_hard M ν rot mf nonneg cap pdf tail hard

open MeasureTheory ClassesNative MachineModel OneCallDecision Relative SingleSchedule EllipticLaw in
open DeterministicClass DeterministicSolver in

theorem elliptic_inapproximable_unless_p_eq_np (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (rot : RotationInvariant ν) {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ}
    (cap : ∀ x,f x≤G) (pdf : projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (hard : NativeHard basis yes)
    (separate : NativeNP≠NativeP) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p → ¬Approximates (ν.map M) (fun _=>c) p) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p → ¬Approximates (ν.map M) (fraction ε) p) ∧
    ¬DeterministicTheorems.Scheme (ν.map M) :=
  DeterministicTheorems.elliptic_unless_p_eq_np M ν rot mf nonneg cap pdf tail hard separate

open MeasureTheory ClassesNative Classes MachineModel ClassesEncoding OneCallDecision FairCoins in
open Relative SingleSchedule EllipticLaw in

theorem elliptic_randomized_factor_implies_np_eq_rp (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (rot : RotationInvariant ν)
    {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ} (cap : ∀ x,f x≤G)
    (pdf : projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (hard : NativeHard basis yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,RandomizedGuarantee.Guarantee (ν.map M) (fun _=>c) p → NativeNP=NativeRP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,RandomizedGuarantee.Guarantee (ν.map M) (fraction ε) p → NativeNP=NativeRP) :=
  EllipticRandomized.randomized M ν rot mf nonneg cap pdf tail hard

open MeasureTheory ProbabilityTheory Set Planar Reduction WordMachine TMCall LayoutCode BinaryOps in
open NormalBins in
open QuantileLemma (cell interior_cell coupling) in
open QuantileMachine (rep) in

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
      (rep q j).num.natAbs.size ≤ 3*q.size+8 ∧ (rep q j).den.size ≤ 2*q.size+7) :=
  QuantileCouplingLemma.quantile_coupling

open LayoutCode in

theorem additive_sampling_guarantee : Execution.Specification SamplingMachine.machine (@AdditiveSampling.encodeInput) :=
  AdditiveSampling.additive_sampling_guarantee

open WordMachine TMTable LayoutCode Planar FairCoins in

theorem additive_sampling_realizations :
    Execution.Specification SamplingMachine.machine (@AdditiveSampling.encodeInput) ∧
    (∀ {s : ℕ} (c : Centres s) (v : Columns s) (ε δ : ℚ) (w : Tape (Execution.coins s ε δ)),
      output c v ε δ w=EmpiricalSelection.validMode (List.ofFn fun i=>rounded c v ε
        (CoinSampling.blocks (SampleSize.draws ε δ) _ w i)) (backup s)) ∧
    (∀ {s : ℕ} (ε δ : ℚ)
      (A : Fin (SampleSize.draws ε δ)→Tape (SeedDim s*SampleSize.indexBits (s+1) ε)→Prop),
      (count (fun w : Tape (Execution.coins s ε δ)=>
        ∀ i,A i (CoinSampling.blocks _ _ w i)):ℝ)/(2:ℝ)^(Execution.coins s ε δ)=
        ∏ i,(count (A i):ℝ)/(2:ℝ)^(SeedDim s*SampleSize.indexBits (s+1) ε)) ∧
    (∀ ε δ : ℚ,0<ε → ε≤1 → 0<δ → δ<1 →
      32*Real.log (2/(δ:ℝ))/(ε:ℝ)^2≤(SampleSize.draws ε δ:ℝ) ∧
      (SampleSize.draws ε δ:ℝ)≤99*Real.log (2/(δ:ℝ))/(ε:ℝ)^2) :=
  ComplementsAdditive.additive_sampling_realizations

open LayoutCode Sites Planar SampleSize WordMachine in

abbrev additiveSamplingMachine : Machine :=
  SamplingMachine.machine

open LayoutCode WordMachine Planar SampleSize Execution FairCoins Reduction in

theorem relative_search_with_lower_bound :
    ∃ C d : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) {a low δ : ℚ},
    0<a → a≤1 → 0<low → low≤1 → 0<δ → δ<1 →
    let p:=GaussianBins.probability (original c v)
    (low:ℝ)≤TypeMaximum.optimum p →
    let ε:=a*low
    let x:=enc (Promises.input c v a low δ)
    let b:=coins s ε δ
    let time:=C*(Promises.budget (s+1) x.length a low δ)^d
    1-(δ:ℝ)≤(count (fun w : Tape b=>∃ t : Faces (s+1),Fallback.Valid t ∧
      Prints (Promises.machine false) x (List.ofFn w) (Promises.faceWord t) time ∧
      (1-(a:ℝ))*TypeMaximum.optimum p≤p t):ℝ)/(2:ℝ)^b :=
  Promises.relative

open WordMachine LayoutCode BinaryOps Planar Execution Sites FairCoins Reduction Grid GridCurves in

theorem relative_search_general :
    ∃ C d : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) {a δ : ℚ},
    (∀ j,GenericInputMap.det (realPoint (v j 0)) (realPoint (v j 1))≠0) →
    0<a → a≤1 → 0<δ → δ<1 →
    let p:=GaussianBins.probability (original c v)
    let ε:=a*low (s+1)
    let x:=enc (SamplingMachine.input c v a δ)
    let W:=SamplingLimits.measure (s+1) x.length a δ
    let b:=coins s ε δ
    let time:=2^(exponent (s+1)*d)*(C*W^d)
    1-(δ:ℝ)≤(count (fun w : Tape b=>∃ t : Faces (s+1),Fallback.Valid t ∧
      Prints PromisesGeneral.machine x (List.ofFn w) (Promises.faceWord t) time ∧
      (1-(a:ℝ))*TypeMaximum.optimum p≤p t):ℝ)/(2:ℝ)^b :=
  PromisesGeneral.relative

set_option maxHeartbeats 800000 in
open MeasureTheory ProbabilityTheory Reduction Planar GaussianBins TypeMaximum GridCurves in

theorem ideal_histogram_recovery {s N : ℕ} (c : Centres s) (v : Columns s)
    (h : ∀ j, GenericInputMap.det (realPoint (v j 0)) (realPoint (v j 1)) ≠ 0)
    (target : PromisesIdeal.Valid s) {g δ : ℝ} (hp : 0<probability (original c v) target.val)
    (hg : 0<g) (hd : 0<δ) (hd' : δ≤1)
    (gap : ∀ u : PromisesIdeal.Valid s,u≠target →
      probability (original c v) u.val≤(1-g)*probability (original c v) target.val)
    (size : 20/(probability (original c v) target.val*g^2)*
      Real.log (2*((types (s+1)).card:ℝ)/δ)≤N) :
    1-δ ≤ (Measure.pi fun _ : Fin N=>Grid.Law s).real
      {z | ∀ u : PromisesIdeal.Valid s, u≠target →
        HistogramBound.count (fun i=>PromisesIdeal.observation c v (z i)) u <
        HistogramBound.count (fun i=>PromisesIdeal.observation c v (z i)) target} :=
  PromisesIdeal.ideal c v h target hp hg hd hd' gap size

open LayoutCode WordMachine Planar SampleSize Execution FairCoins Reduction in

theorem histogram_recovery_machine :
    ∃ C d : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) (target : Faces (s+1)) {γ low δ : ℚ},
    0<γ → γ≤1 → 0<low → low≤1 → 0<δ → δ<1 →
    let p:=GaussianBins.probability (original c v)
    (low:ℝ)≤p target → (∀ t,Fallback.Valid t → t≠target → p t≤(1-(γ:ℝ))*p target) →
    let ε:=low*γ/2
    let x:=enc (Promises.input c v γ low δ)
    let b:=coins s ε δ
    let time:=C*(Promises.budget (s+1) x.length γ low δ)^d
    1-(δ:ℝ)≤(count (fun w : Tape b=>Prints (Promises.machine true) x (List.ofFn w)
      (Promises.faceWord target) time):ℝ)/(2:ℝ)^b :=
  Promises.recovery

open IncirclePolynomial LocalCircumdisk LocalFaces in

theorem hull_edge_iff_single_face {n : ℕ} (y : Fin n → GridCurves.Point) (x : Fin n → ℂ)
    (gen : ComplementsHullEdges.Generic (fun i=>(((y i).1:ℝ)+(x i).re,((y i).2:ℝ)+(x i).im)))
    (three : 3≤n) {i j : Fin n} (ij : i≠j) :
    ((Reduction.observed y x).filter (fun F=>i∈F ∧ j∈F)).card=1 ↔
      ComplementsHullEdges.HullEdge (fun i=>(((y i).1:ℝ)+(x i).re,((y i).2:ℝ)+(x i).im)) i j :=
  ComplementsHullEdges.observed_hull_edge_iff y x gen three ij

open IncirclePolynomial LocalCircumdisk LocalFaces in

theorem hull_edges_determined_by_type {L : Type*} [Fintype L] [DecidableEq L] {loc : L → Point} {loc' : L → Point} (gen : ComplementsHullEdges.Generic loc) (gen' : ComplementsHullEdges.Generic loc')
    (three : 3≤Fintype.card L) (same : labelledTriangles loc Finset.univ=labelledTriangles loc' Finset.univ)
    {i j : L} (ij : i≠j) : ComplementsHullEdges.HullEdge loc i j ↔ ComplementsHullEdges.HullEdge loc' i j :=
  ComplementsHullEdges.hull_determined gen gen' three same ij

open MeasureTheory IncirclePolynomial StabilityGeneric StabilityFaces LocalCircumdisk Strip in

theorem general_position_almost_surely [Fintype L] (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    (M : ℂ ≃L[ℝ] ℂ) (common : ∀ u : ℂ, ‖u‖=1 → ν.map (fun z => inner ℝ u z)=μ)
    {G : ℝ} (hG : 0≤G) (dom : μ ≤ ENNReal.ofReal G • volume)
    (c : Sites L) {s : ℝ} (hs : s≠0) :
    ∀ᵐ w : L→ℂ ∂Measure.pi (fun _ => ν.map M),
      NoCollinear (fun i => point (c i) s (w i)) ∧ NoCocircular (fun i => point (c i) s (w i)) :=
  Diffuse.general_position ν μ M common hG dom c hs

open MeasureTheory ClassesNative HardnessCore HardnessSearch in
open Relative (fraction) in

theorem gaussian_half_factor_search_np_hard (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (Search PlanarGaussian.law (fun _=>1/2)) :=
  HardnessTheorems.gaussian_half hard

open MeasureTheory ProbabilityTheory Filter Set IncirclePolynomial StabilityFaces in
open StabilityGeneric TypeClassifier in
open scoped Topology ENNReal in

theorem small_noise_centre_mode {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] {c : Sites (Fin n)}
    (g : Stability.Generic c) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      UnitScale.IsMode (Measure.pi fun _ : Fin n => ν)
        (fun x => Stability.type (fun i => point (c i) σ (x i))) (Stability.type c) ∧
      ∀ T, T ≠ Stability.type c →
        (Measure.pi fun _ : Fin n => ν).real {x | Stability.type (fun i => point (c i) σ (x i)) = T} <
        (Measure.pi fun _ : Fin n => ν).real {x | Stability.type (fun i => point (c i) σ (x i)) = Stability.type c} :=
  Stability.small_noise_mode ν g

open MeasureTheory ProbabilityTheory Filter Set IncirclePolynomial StabilityFaces in
open StabilityGeneric TypeClassifier in
open scoped Topology ENNReal in

theorem gaussian_small_noise_centre_mode {n : ℕ} {c : Sites (Fin n)} (g : Stability.Generic c) :
    Tendsto (fun σ : ℝ => (Measure.pi fun _ : Fin n => PlanarGaussian.law).real
      {x | Stability.type (fun i => point (c i) σ (x i)) = Stability.type c}) (𝓝[>] 0) (𝓝 1) ∧
    ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      UnitScale.IsMode (Measure.pi fun _ : Fin n => PlanarGaussian.law)
        (fun x => Stability.type (fun i => point (c i) σ (x i))) (Stability.type c) ∧
      ∀ T, T ≠ Stability.type c →
        (Measure.pi fun _ : Fin n => PlanarGaussian.law).real
          {x | Stability.type (fun i => point (c i) σ (x i)) = T} <
        (Measure.pi fun _ : Fin n => PlanarGaussian.law).real
          {x | Stability.type (fun i => point (c i) σ (x i)) = Stability.type c} :=
  Stability.gaussian_small_noise g

open MeasureTheory ProbabilityTheory Filter Set IncirclePolynomial StabilityFaces in
open StabilityGeneric TypeClassifier in
open scoped Topology ENNReal in

theorem stable_regime_centre_type {n : ℕ} {c : Sites (Fin n)} (g : Stability.Generic c) :
    ∃ r > 0, ∀ (ν : Measure ℂ) [IsProbabilityMeasure ν] (b : ℝ), ν {z | b < ‖z‖} = 0 →
      ∀ k : ℝ, 0 < k → b < k * r →
        (∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), Stability.type (Stability.shift (fun i => k • c i) x) = Stability.type c) ∧
        (Measure.pi fun _ : Fin n => ν).real {x | Stability.type (Stability.shift (fun i => k • c i) x) = Stability.type c} = 1 ∧
        UnitScale.IsMode (Measure.pi fun _ : Fin n => ν)
          (fun x => Stability.type (Stability.shift (fun i => k • c i) x)) (Stability.type c) ∧
        ∀ T, UnitScale.IsMode (Measure.pi fun _ : Fin n => ν)
          (fun x => Stability.type (Stability.shift (fun i => k • c i) x)) T → T = Stability.type c :=
  Stability.stable_regime g

open MeasureTheory ProbabilityTheory Filter Set IncirclePolynomial StabilityFaces in
open StabilityGeneric TypeClassifier in
open scoped Topology ENNReal in

theorem uniform_disk_stable_regime {n : ℕ} {c : Sites (Fin n)} (g : Stability.Generic c) :
    ∃ r > 0, ∀ s : ℝ, 0 < s → ∀ k : ℝ, 0 < k → s < k * r →
      (Measure.pi fun _ : Fin n => LawsDisk.uniformDisk s).real
        {x | Stability.type (Stability.shift (fun i => k • c i) x) = Stability.type c} = 1 ∧
      ∀ T, UnitScale.IsMode (Measure.pi fun _ : Fin n => LawsDisk.uniformDisk s)
        (fun x => Stability.type (Stability.shift (fun i => k • c i) x)) T ↔ T = Stability.type c :=
  Stability.uniformDisk_stable g

open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal in
open LineDensity LinePath GaussianShift NormalCDF in

theorem gaussian_translation_total_variation {n} {σ : ℝ} (hσ : 0 < σ) (μ μ' : Vector n) :
    IsGreatest {r | ∃ E, MeasurableSet E ∧ r = |(Translation.law μ σ).real E - (Translation.law μ' σ).real E|}
      (2 * phi (Translation.length (μ - μ') / (2 * σ)) - 1) ∧
    Translation.tv (Translation.law μ σ) (Translation.law μ' σ) = 2 * phi (Translation.length (μ - μ') / (2 * σ)) - 1 :=
  Translation.total_variation hσ μ μ'

open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal in
open LineDensity LinePath GaussianShift NormalCDF in

theorem gaussian_translation_chain {n} {σ : ℝ} (hσ : 0 < σ) (μ μ' : Vector n) :
    Translation.tv (Translation.law μ σ) (Translation.law μ' σ) = 2 * phi (Translation.length (μ - μ') / (2 * σ)) - 1 ∧
    2 * phi (Translation.length (μ - μ') / (2 * σ)) - 1 ≤ Translation.length (μ - μ') / (σ * Real.sqrt (2 * Real.pi)) ∧
    Translation.length (μ - μ') / (σ * Real.sqrt (2 * Real.pi)) ≤ Translation.length (μ - μ') / (2 * σ) :=
  Translation.translation_chain hσ μ μ'

open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal in
open LineDensity LinePath GaussianShift NormalCDF in

theorem gaussian_translation_type_bound {n} {σ : ℝ} (hσ : 0 < σ) (μ μ' : Vector (n+n))
    (T : Reduction.Faces n) :
    |Translation.typeProb σ μ T - Translation.typeProb σ μ' T| ≤ 2 * phi (Translation.length (μ - μ') / (2 * σ)) - 1 ∧
    |Translation.typeProb σ μ T - Translation.typeProb σ μ' T| ≤ Translation.length (μ - μ') / (σ * Real.sqrt (2 * Real.pi)) ∧
    |Translation.typeProb σ μ T - Translation.typeProb σ μ' T| ≤ Translation.length (μ - μ') / (2 * σ) :=
  Translation.pinsker_types hσ μ μ' T

open MeasureTheory ProbabilityTheory IncirclePolynomial StabilityFaces StabilityGeneric in
open TypeClassifier Reduction GaussianFour GaussianFourEvent GaussianFourGeometry GaussianShift in
open LineDensity LinePath in

theorem four_site_centre_perturbation (m : Sites (Fin 4)) (close : RemarksPerturbation.gap m < 0.23^2)
    (inside : RemarksPerturbation.StrictlyInside (m 0) (m 1) (m 2) (m 3)) :
    (NoCollinear m ∧ NoCocircular m ∧ classify m = some centreFaces) ∧
    (∀ T, |(base 8).real (RemarksPerturbation.movedEvent m T) - (base 8).real (actualEvent T)| ≤
      Real.sqrt (Real.exp (RemarksPerturbation.gap m / 400) - 1) / 2) ∧
    Real.sqrt (Real.exp (RemarksPerturbation.gap m / 400) - 1) / 2 ≤ Real.sqrt (RemarksPerturbation.gap m) / 40 * (1 + RemarksPerturbation.gap m / 800) ∧
    Real.sqrt (Real.exp (RemarksPerturbation.gap m / 400) - 1) / 2 < 0.0058 ∧
    ∀ S : Finset (Fin 4),
      (S.card = 2 → 0.0981 < (base 8).real (RemarksPerturbation.movedEvent m (encode S))) ∧
      (S.card = 3 → (base 8).real (RemarksPerturbation.movedEvent m (encode S)) < 0.0978) :=
  RemarksPerturbation.remark m close inside

open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal in
open LineDensity LinePath GaussianShift NormalCDF IncirclePolynomial StabilityFaces in
open StabilityGeneric TypeClassifier Reduction GaussianFour GaussianFourEvent in
open GaussianFourGeometry RemarksPerturbation in

theorem four_site_centre_perturbation_constant (m : Sites (Fin 4)) (close : gap m < 0.23 ^ 2)
    (inside : StrictlyInside (m 0) (m 1) (m 2) (m 3)) :
    (NoCollinear m ∧ NoCocircular m ∧ classify m = some centreFaces) ∧
    (∀ T, |(base 8).real (movedEvent m T) - (base 8).real (actualEvent T)| ≤
      Real.sqrt (gap m) / 40) ∧
    Real.sqrt (gap m) / 40 < 0.0058 ∧
    ∀ S : Finset (Fin 4),
      (S.card = 2 → 0.0981 < (base 8).real (movedEvent m (encode S))) ∧
      (S.card = 3 → (base 8).real (movedEvent m (encode S)) < 0.0978) :=
  Translation.remark_constant m close inside

open MeasureTheory Filter in
open scoped Topology in
open LineDensity Reduction TypeMaximum RationalMode TieWitness RankConclusion RankPerturb in

theorem centre_or_samples_rule : ∃ L : ℝ, ∀ᶠ n : ℕ in atTop,
    (MeasuresRank (means n) L ∧
      ∀ (N : ℕ) (rule : (Fin N → Vector (n+n)) → Faces n), RemarksSampling.CentreOrSample rule → 0 < N →
        ∀ T, Fallback.faces n ≠ T →
          RemarksSampling.success (means n) rule T < 3 * N / ((n-1).factorial : ℝ)) ∧
    ∀ U ∈ 𝓝 (means n), ∃ q : Fin (n+n) → ℚ, ∃ t ∈ types n,
      let b : Vector (n+n) := fun i => (q i : ℝ)
      b ∈ U ∧ MeasuresRank b L ∧ (∀ s ∈ types n, s ≠ t → prob b s < prob b t) ∧
      Fallback.faces n ≠ t ∧
      ∀ (N : ℕ) (rule : (Fin N → Vector (n+n)) → Faces n), RemarksSampling.CentreOrSample rule → 0 < N →
        RemarksSampling.success b rule t ≤ 1 - (1 - prob b t) ^ N ∧ 1 - (1 - prob b t) ^ N ≤ N * prob b t ∧
        RemarksSampling.success b rule t < 3 * N / ((n-1).factorial : ℝ) ∧
        ∀ δ : ℝ, δ ≤ RemarksSampling.success b rule t → δ * (n-1).factorial / 3 < N :=
  RemarksSampling.remark

open MeasureTheory Set Filter Topology in
open scoped ENNReal in
open Truncation EllipticLaw CauchyProjection LawsCauchy in

theorem cauchy_tail_ratio_tendsto_zero :
    Tendsto (fun t => joint (projection cauchy) t t / mean (projection cauchy) t) (𝓝[>] 0) (𝓝 0) :=
  CauchySeparation.cauchy_ratio_tendsto

open MeasureTheory Set Filter Topology in
open scoped ENNReal in
open Truncation EllipticLaw CauchyProjection HeavyTailsLog in

theorem log_tail_bridge_weight_comparable {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (4:ℝ) ^ (-η) / 4 * mean (projection (law η)) t ≤
      joint (projection (law η)) t t :=
  CauchyLogTails.log_comparable hη

open MeasureTheory Set in
open scoped ENNReal in
open MostLikelyDelaunay CellTests FieldResponse Bridge DecisionCell in

theorem asymmetric_zero_field_marginal {t t' : ℝ} [Fact (0 < t')] (hle : t' ≤ t) (ht : t ≤ 1/2) :
    NegativeScalar.shifted (NegativeScalar.width t') ≤ ENNReal.ofReal (NegativeScalar.width t')⁻¹ • volume ∧
    ¬ MeasurePreserving (fun x : ℝ => -x) (NegativeScalar.shifted (NegativeScalar.width t')) (NegativeScalar.shifted (NegativeScalar.width t')) ∧
    (∀ {κ : Type*} [Fintype κ] (g : LinearCycle κ) (d : κ) (sh : Shape),
      g.a d = wa sh t → g.b d = wb t → g.c d = wc sh t →
        bias (NegativeScalar.shifted (NegativeScalar.width t')) g d 0 = 1 ∧
        (g.field d = 0 → cycleNoiseLaw (NegativeScalar.shifted (NegativeScalar.width t')) κ {x | 0 < g.value x d} = 1)) ∧
    ∫ e, response (NegativeScalar.shifted (NegativeScalar.width t')) (wa .corner t') (wb t') (wc .corner t') e
      ∂(NegativeScalar.shifted (NegativeScalar.width t')).prod (NegativeScalar.shifted (NegativeScalar.width t')) = -1 :=
  NegativeScalar.unbalanced_block hle ht

open MeasureTheory Set in
open scoped ENNReal in
open MostLikelyDelaunay in

theorem no_common_projection_scale :
    IsProbabilityMeasure NegativePlanar.planar ∧ Strip.BoundedStrips NegativePlanar.planar 1 ∧
    MeasurePreserving (fun z : ℂ => -z) NegativePlanar.planar NegativePlanar.planar ∧
    ¬ ∃ (μ : Measure ℝ) (s : ℂ → ℝ), (∀ u : ℂ, ‖u‖ = 1 → 0 < s u) ∧
      ∀ u : ℂ, ‖u‖ = 1 → NegativePlanar.planar.map (fun z => inner ℝ u z) = μ.map (fun x => s u * x) :=
  NegativePlanar.shapes_differ

open MeasureTheory Set in
open scoped ENNReal in
open MostLikelyDelaunay IncirclePolynomial in

theorem stretch_flips_incircle :
    0 < orient (1, 0) (0, 1) (-1, 0) ∧ 0 < orient (NegativePlanar.stretch (1, 0)) (NegativePlanar.stretch (0, 1)) (NegativePlanar.stretch (-1, 0)) ∧
    0 < incircle (1, 0) (0, 1) (-1, 0) (0, -1/2) ∧
    incircle (NegativePlanar.stretch (1, 0)) (NegativePlanar.stretch (0, 1)) (NegativePlanar.stretch (-1, 0)) (NegativePlanar.stretch (0, -1/2)) < 0 :=
  NegativePlanar.stretch_flips

open MeasureTheory ClassesNative HardnessCore HardnessSearch in
open Relative (fraction) in

theorem radial_decaying_factor_search_np_hard (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) : SearchHard (Search ν (fraction ε)) :=
  HardnessTheorems.decaying_factor ν hm pos upper radial density tail hε lε hard

open MeasureTheory ClassesNative MachineModel OneCallDecision Relative SingleSchedule EllipticLaw in
open DeterministicClass DeterministicSolver in

theorem radial_decaying_factor_implies_p_eq_np (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (p : Coded.Algorithm) (det : Deterministic p) (approx : Approximates ν (fraction ε) p)
    (hard : NativeHard basis yes) : NativeNP=NativeP :=
  DeterministicTheorems.decaying_np_eq_p ν hm pos upper radial density tail hε lε p det approx hard

open MeasureTheory ClassesNative Classes MachineModel ClassesEncoding OneCallDecision FairCoins in
open Relative WordMachine WordKernel SingleSchedule ReplyMachine TMTable in

theorem radial_randomized_decaying_factor_implies_np_eq_rp (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (p : Coded.Algorithm) (approx : RandomizedGuarantee.Guarantee ν (fraction ε) p)
    (hard : NativeHard basis yes) : NativeNP=NativeRP :=
  RandomizedCollapse.decaying_np_eq_rp ν hm pos upper radial density tail hε lε p approx hard

open SortingLower.CompTree in

theorem merge_sort_comparisons {n : ℕ} {α : Type*} [LinearOrder α] (x : Fin n → α) :
    comparisons (SortingLower.mergeSortTree n) x ≤ n*(n.log2+1) :=
  SortingLower.merge_sort_comparisons x

open SortingLower.CompTree in

theorem merge_sort_sorts {n : ℕ} {α : Type*} [LinearOrder α] : SortingLower.Sorts α (SortingLower.mergeSortTree n) :=
  SortingLower.merge_sort_sorts

open MeasureTheory ProbabilityTheory LineDensity LinePath in
open scoped BigOperators ENNReal NNReal in

theorem unique_oriented_mode {n : ℕ} (d : Vector n) (hd : Function.Injective d) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃! π : Equiv.Perm (Fin n), ∀ σ, orderProbability d v σ ≤ orderProbability d v π :=
  SortingStrict.unique_mode d hd hv

open MeasureTheory ProbabilityTheory LineDensity LinePath in
open scoped BigOperators ENNReal NNReal in

theorem oriented_mode_iff_sorted {n : ℕ} (d : Vector n) (hd : Function.Injective d) {v : ℝ≥0} (hv : v ≠ 0)
    (π : Equiv.Perm (Fin n)) :
    (∀ σ, orderProbability d v σ ≤ orderProbability d v π) ↔ π = Tuple.sort d :=
  SortingStrict.mode_iff d hd hv π

open MeasureTheory Set Filter Topology in
open scoped ENNReal in
open EllipticLaw WitnessGaussian RadialProjection SingleSchedule Relative Reduction DecoderBits in
open DecoderFaces RadialCorrectness Preprocessing Specification OraclePrograms GraphShape in
open GridEdgeListProducer RadialHardness FaceCost in
open scoped DictPrimitives in

theorem cauchy_one_call_reduction :
    ∃ (F : Constants) (C k : ℕ), ∀ g : Graph,
      let p := prepare F g.raw
      let Q := semantic F g
      p.val.1 = List.ofFn Q.centres ∧ Function.Injective Q.centres ∧
      GenericPosition.general (Finset.univ.image Q.centres) ∧
      width p.val + p.cost ≤ C * (bits g + 1)^k ∧
      ∀ oracle : Oracle, ModalReply LawsCauchy.cauchy Q (oracle p.val.1) →
        let prog := reduction F g.raw
        calls oracle prog = 1 ∧ Original.maximum g.raw (evaluate oracle prog).val.toFinset ∧
        (evaluate oracle prog).cost ≤ C * (bits g + 1)^k :=
  LawsCauchy.cauchy_one_call_reduction

open MeasureTheory Set Filter Topology in
open scoped ENNReal in
open EllipticLaw WitnessGaussian RadialProjection SingleSchedule Relative Reduction DecoderBits in
open DecoderFaces RadialCorrectness Preprocessing Specification OraclePrograms GraphShape in
open GridEdgeListProducer RadialHardness FaceCost in
open scoped DictPrimitives in

theorem cauchy_factor_reductions :
    (∀ c : ℝ, 0 < c → c ≤ 1 → ∃ (F : Constants) (k C d : ℕ),
      ReductionAt LawsCauchy.cauchy (fun _ => c) F k C d) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ (F : Constants) (k C d : ℕ),
      ReductionAt LawsCauchy.cauchy (fraction ε) F k C d) :=
  LawsCauchy.cauchy_factor

open MeasureTheory Set ProbabilityTheory in
open scoped ENNReal in
open EllipticLaw WitnessGaussian RadialProjection SingleSchedule Relative in

theorem uniform_disk_factor_reductions {s : ℝ} (hs : 0 < s) :
    (∀ c : ℝ, 0 < c → c ≤ 1 → ∃ (F : Constants) (k C d : ℕ),
      ReductionAt (LawsDisk.uniformDisk s) (fun _ => c) F k C d) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ (F : Constants) (k C d : ℕ),
      ReductionAt (LawsDisk.uniformDisk s) (fraction ε) F k C d) :=
  LawsDisk.uniformDisk_factor hs

open MeasureTheory Set Filter Topology in
open scoped ENNReal in
open HeavyTailsRadial HeavyTailsAdmissible in

theorem beta_tail_law_admissible {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) : Admissible (HeavyTailsBeta.law β) (HeavyTailsBeta.density β) :=
  HeavyTailsBeta.admissible hβ hβ1

open MeasureTheory Set Filter Topology in
open scoped ENNReal in
open HeavyTailsRadial HeavyTailsAdmissible in

theorem log_tail_law_admissible {η : ℝ} (hη : 0 < η) : Admissible (HeavyTailsLog.law η) (HeavyTailsLog.density η) :=
  HeavyTailsLog.admissible hη

open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open EllipticLaw WitnessGaussian SingleSchedule Relative in

theorem gaussian_covariance_elliptic_reductions {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {ν : Measure ℂ}
    (hν : LawsGaussian.IsGaussianCov S ν) :
    ∃ F : Constants,
      (∀ c : ℝ, 0 < c → c ≤ 1 → ∃ k C d : ℕ, ReductionAt ν (fun _ => c) F k C d) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k C d : ℕ, ReductionAt ν (fraction ε) F k C d) :=
  LawsGaussian.gaussianCov_elliptic_reductions hS hν

open MeasureTheory Set in
open scoped ENNReal in
open EllipticLaw WitnessGaussian RadialProjection in

theorem radial_laws_elliptic_hypotheses {ν : Measure ℂ} (h : RadialHypotheses ν) : EllipticHypotheses ν :=
  LawsRadial.elliptic_of_radial h

open MeasureTheory Set in
open scoped ENNReal in
open EllipticLaw WitnessGaussian RadialProjection in

theorem sqrt_law_elliptic_hypotheses : EllipticHypotheses LawsSqrt.sqrtLaw :=
  LawsSqrt.sqrtLaw_elliptic

open MeasureTheory Set Filter Topology in
open scoped ENNReal in
open HeavyTailsRadial HeavyTailsAdmissible in

theorem beta_tail_law_no_positive_moment {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {a : ℝ} (ha : 0 < a) :
    ¬ Integrable (fun z : ℂ => ‖z‖ ^ a) (HeavyTailsBeta.law β) :=
  HeavyTailsBeta.not_integrable hβ hβ1 ha

open MeasureTheory Set in
open scoped ENNReal in
open EllipticLaw WitnessGaussian RadialProjection in

theorem sqrt_law_density_unbounded :
    ¬ ∃ (f : ℂ → ℝ) (K : ℝ), (∀ z, f z ≤ K) ∧
      LawsSqrt.sqrtLaw = volume.withDensity (fun z => ENNReal.ofReal (f z)) :=
  LawsSqrt.sqrtLaw_unbounded

open MeasureTheory Set Filter Topology in
open scoped ENNReal in
open HeavyTailsCantor HeavyTailsArcsine in

theorem singular_law_mutually_singular : HeavyTailsSingular.singularLaw ⟂ₘ volume :=
  HeavyTailsSingular.mutuallySingular

open MeasureTheory Set Filter Topology in
open scoped ENNReal in
open HeavyTailsCantor HeavyTailsArcsine SingleSchedule Relative in

theorem singular_law_elliptic_reductions (M : ℂ ≃L[ℝ] ℂ) :
    ∃ F : Constants,
      (∀ c : ℝ, 0 < c → c ≤ 1 → ∃ k C d : ℕ, ReductionAt (HeavyTailsSingular.singularLaw.map M) (fun _ => c) F k C d) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k C d : ℕ,
        ReductionAt (HeavyTailsSingular.singularLaw.map M) (fraction ε) F k C d) :=
  HeavyTailsSingular.singular_elliptic_reductions M

open MeasureTheory Set in
open scoped ENNReal in
open EllipticLaw WitnessGaussian SingleSchedule Relative in

theorem radial_hypotheses_scaling {ν : Measure ℂ} (h : RadialHypotheses ν) {c : ℝ} (hc : c ≠ 0) :
    RadialHypotheses (ν.map (fun z : ℂ => c • z)) :=
  LawsScaling.radial_smul h hc

open MeasureTheory Set in
open scoped ENNReal in
open EllipticLaw WitnessGaussian SingleSchedule Relative in

theorem elliptic_reductions_scaling {Y : Measure ℂ} (hY : EllipticHypotheses Y) (M : ℂ ≃L[ℝ] ℂ) {c : ℝ}
    (hc : c ≠ 0) :
    ∃ F : Constants,
      (∀ c' : ℝ, 0 < c' → c' ≤ 1 → ∃ k C d : ℕ,
        ReductionAt ((Y.map M).map (fun z : ℂ => c • z)) (fun _ => c') F k C d) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k C d : ℕ,
        ReductionAt ((Y.map M).map (fun z : ℂ => c • z)) (fraction ε) F k C d) :=
  LawsScaling.elliptic_reductions_smul hY M hc

open WordMachine TMTable LayoutCode Planar SampleSize in
open Sites (sites) in
open DeterministicCore DeterministicWords in

theorem deterministic_enumeration :
    ∃ C a : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) {ε : ℚ},
    0<ε → ε≤1 →
    let n:=s+1
    let q:=bins n ε
    let x:=DeterministicMachine.input c v ε
    let p:=GaussianBins.probability (original c v)
    ∃ t : Reduction.Faces n, Fallback.Valid t ∧
      TypeMaximum.optimum p-(ε:ℝ)≤p t ∧ (q:ℚ)<8*(n:ℚ)^4/ε ∧
      ∃ steps last, steps≤C*(x.length+n+q^(2*n)+1)^a ∧
        Runs DeterministicMachine.routine.control steps (start (compile DeterministicMachine.routine.control 0) x []) last ∧
        DeterministicMachine.routine.control (key last)=none ∧ last.outRev.reverse=enc (Faces.code n t) :=
  DeterministicMachine.deterministic

open WordMachine TMTable LayoutCode Planar FairCoins in

theorem deterministic_enumeration_time : ∃ K a : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) {ε : ℚ},
    0<ε → ε≤1 →
    let n:=s+1
    let x:=DeterministicMachine.input c v ε
    let p:=GaussianBins.probability (original c v)
    ∃ t : Reduction.Faces n,Fallback.Valid t ∧
      TypeMaximum.optimum p-(ε:ℝ)≤p t ∧
      ∃ (steps : ℕ) (last : _),(steps:ℝ)≤K*((x.length:ℝ)+1)^a*(2*(n:ℝ)/ε)^(15*n*a) ∧
        Runs DeterministicMachine.routine.control steps
          (start (compile DeterministicMachine.routine.control 0) x []) last ∧
        DeterministicMachine.routine.control (key last)=none ∧
        last.outRev.reverse=enc (Faces.code n t) :=
  ComplementsAdditive.deterministic_time

end MostLikelyDelaunay.Results
