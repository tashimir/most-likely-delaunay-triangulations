-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.Enumerated
import MostLikelyDelaunay.ProbabilityGlobal
import MostLikelyDelaunay.StabilityCharts

namespace MostLikelyDelaunay.CandidateTemplate
open GridCurves CellRealization OrthogonalVisibility Probability GeometryLabels
open GridEdgeListProducer GridSparseLabels SingleConstruction Enumerated

abbrev Block (cap : ℕ) := Fin (table cap).length
def j (b : Block cap) := ((table cap).get b).1
def k (b : Block cap) := ((table cap).get b).2.1
def num (b : Block cap) := ((table cap).get b).2.2
def t (b : Block cap) := scale (j b)
def u (b : Block cap) := scale (k b)
def field (b : Block cap) := FieldGrid.field (FieldGrid.dyadicStart (2*j b+k b)) (num b)
theorem params (b : Block cap) : (0<t b ∧ t b<1/4) ∧ (0<u b ∧ u b<1/4) := valid ((table cap).get_mem b)

structure Template (raw : List Arc) where
  D : Bars (names raw).length (encoded raw).length
  rep : RoutingInput.Represents D (encoded raw).get
  contacts : GridCellContactModel.Contacts D
  size : (VisibilityOutline.centres D).length≤96643*((names raw).length+1)^3
  allScales : ∀ {t u : ℚ},(0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
    baseSites raw t u=allSites (records D t u) ∧
    baseCentres raw t u=(VisibilityOutline.centres D).map centre ∧
    DrawingToCells.CompletionInput (baseSites raw t u) (baseCentres raw t u)

theorem exists_template {raw : List Arc} (deg : Degree raw) (sim : Simple raw) (plan : Planar raw) :
    Nonempty (Template raw) := by
  obtain ⟨D,h,H,_,allScales⟩:=common deg sim plan
  have q : 0<(1/8:ℚ) ∧ (1/8:ℚ)<1/4 := by norm_num
  obtain ⟨_,_,run⟩:=GridRawContactGeometry.contact_layout
  obtain ⟨r,eq,_,_,bound,_⟩:=run raw q q deg sim plan
  have cnt:=congrArg List.length (allScales q q).2.1
  simp only [baseCentres,eq,Option.map_some,Option.getD_some,List.length_map] at cnt
  exact ⟨⟨D,h,H,cnt ▸ bound,allScales⟩⟩

variable {raw : List Arc} (A : Template raw)

def cell (b : Block cap) (a : Cells A.D) := GeometryAssembly.moveCell
  (Separate.radius (p raw cap) (c raw cap)) b (actualCell A.D (t b) (u b) a)

theorem base (b : Block cap) : p raw cap b=allSites (records A.D (t b) (u b)) :=
  (A.allScales (params b).1 (params b).2).1
theorem centres (b : Block cap) : c raw cap b=CellRealization.centres (records A.D (t b) (u b)) :=
  (A.allScales (params b).1 (params b).2).2.1.trans (GridCellContactModel.centres_exact ..).symm
include A in
theorem ready {cap : ℕ} (b : Block cap) : DrawingToCells.CompletionInput (p raw cap b) (c raw cap b) :=
  (A.allScales (params b).1 (params b).2).2.2
include A in
theorem spec (cap : ℕ) : CompletionTheorem.Specification (P raw cap) (S raw cap) :=
  let ⟨_,_,complete⟩:=SingleAssembly.complete; (complete _ _ (ready A)).1

theorem belongs (b : Block cap) (a : Cells A.D) : centre (actualCell A.D (t b) (u b) a).pos∈c raw cap b := by
  rw [centres A];exact List.mem_map.mpr ⟨_,cell_mem ..,rfl⟩

theorem valid_cell (b : Block cap) (a : Cells A.D) :
    0<(cell A b a).t ∧ (cell A b a).t<1/4 :=
  canonical_parameters A.D (params b).1 (params b).2 (actualCell A.D (t b) (u b) a) (cell_mem ..)

noncomputable def chart (b : Block cap) (a : Cells A.D) : Chart (sites raw cap) (cell A b a) :=
  (GeometryAssembly.assembled (ready A) b (actualCell A.D (t b) (u b) a) (valid_cell A b a) (belongs A b a) (by
    intro x hx;rw [base A];exact List.mem_flatMap.mpr ⟨_,cell_mem ..,hx⟩)).some

def label {cap : ℕ} := globalLabel A.D (@t cap) u (p raw cap) (c raw cap) (base A) (ready A)
theorem distinct (cap : ℕ) : Function.Injective (fun w : Σ _ : Block cap, Slots A.D => label A w.1 w.2) :=
  global_inj _ A.contacts _ _ (fun i=>(params i).1) (fun i=>(params i).2) _ _ _ _

theorem separation (cap : ℕ) : ∀ w z : Σ _ : Block cap,Cells A.D,w.1≠z.1 →
    16≤LatticePacking.sqdist (LatticePacking.centre (cell A w.1 w.2).pos) (LatticePacking.centre (cell A z.1 z.2).pos) := by
  intro w z ne
  have q:= Separate.separated ne (Separate.fits (ps:=p raw cap) (cs:=c raw cap) (.inr (belongs A w.1 w.2)))
    (Separate.fits (.inr (belongs A z.1 z.2)))
  rw [←GeometryAssembly.cen,←GeometryAssembly.cen] at q
  change 16≤LatticePacking.sqdist (LatticePacking.centre _) (LatticePacking.centre _)
  dsimp [LatticePacking.sqdist,LatticePacking.centre,VoronoiSegment.sq,CellRealization.centre] at *
  exact_mod_cast q

theorem injective (cap : ℕ) : Function.Injective (fun w : Σ _ : Block cap,Cells A.D => (cell A w.1 w.2).pos) := by
  rintro ⟨b,x⟩ ⟨d,y⟩ h
  by_cases e : b=d
  · subst d
    have same : (actualCell A.D (t b) (u b) x).pos=(actualCell A.D (t b) (u b) y).pos := by
      apply Prod.ext
      · exact add_right_cancel (congrArg Prod.fst h)
      · exact (congrArg Prod.snd h : (cell A b x).pos.2=(cell A b y).pos.2)
    exact congrArg (Sigma.mk b) (positions_injective A.D A.contacts same)
  · have far:=separation A cap ⟨b,x⟩ ⟨d,y⟩ e
    simp only at h far
    rw [h] at far
    norm_num [LatticePacking.sqdist] at far

theorem covers (cap : ℕ) : ∀ v∈(S raw cap).toFinset,∃ w : Σ _ : Block cap,Cells A.D,
    centre (cell A w.1 w.2).pos=v := by
  intro v mem
  obtain ⟨b,z,hz,rfl⟩:=Separate.mem_records.mp (List.mem_toFinset.mp mem)
  rw [centres A] at hz
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hz
  simp only [records,CycleRecords.cells,List.mem_append,List.mem_flatMap,List.mem_ofFn,List.mem_map] at hc
  rcases hc with ⟨_,⟨i,rfl⟩,w,hw,rfl⟩|⟨_,⟨e,rfl⟩,rfl⟩
  · refine ⟨⟨b,.inl ⟨i,locate A.D w hw⟩⟩,?_⟩
    change centre (GeometryAssembly.moveCell _ b (CycleRecords.cycleRecord _ (window _ _))).pos=_
    exact (congrArg (fun w => centre (GeometryAssembly.moveCell (Separate.radius (p raw cap) (c raw cap)) b
      (CycleRecords.cycleRecord (t b) w)).pos) (Probability.recover A.D (v:=i) w hw)).trans (GeometryAssembly.cen ..)
  · exact ⟨⟨b,.inr e⟩,GeometryAssembly.cen ..⟩

end MostLikelyDelaunay.CandidateTemplate
