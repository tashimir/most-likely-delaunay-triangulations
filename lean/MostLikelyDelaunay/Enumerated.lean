-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.SingleConstruction
import MostLikelyDelaunay.JointCharts
import MostLikelyDelaunay.ProbabilitySites

namespace MostLikelyDelaunay.Enumerated
open GridEdgeListProducer GridSparseLabels SingleConstruction Probability
open OrthogonalVisibility CellRealization MeasureTheory

abbrev Entry := ℕ×ℕ×ℕ
def table (cap : ℕ) : List Entry :=
  ((List.range (cap+1)).product ((List.range (cap+1)).product (List.range (12*cap+1)))).filter
    (fun q => decide (3≤q.1 ∧ q.1≤q.2.1 ∧ q.2.2≤4*(2*q.1+q.2.1) ∧
       (q.2.2=0 ∨ FieldGrid.field (FieldGrid.dyadicStart (2*q.1+q.2.1)) (q.2.2-1)<1/4)))

theorem listed (cap : ℕ) (q : Entry) : q∈table cap ↔ q∈CandidateList.indices cap := by
  obtain ⟨a,b,c⟩:=q
  simp [table,CandidateList.indices,Finset.product_eq_sprod]

theorem size (cap : ℕ) : (table cap).length≤13*(cap+1)^3 := by
  calc (table cap).length ≤ ((List.range (cap+1)).product ((List.range (cap+1)).product (List.range (12*cap+1)))).length :=
         List.length_filter_le ..
       _ = (cap+1)*((cap+1)*(12*cap+1)) := by simp [List.product,List.length_flatMap,Nat.mul_comm]
       _ ≤ _ := by ring_nf;omega

def scale (j : ℕ) : ℚ := (1/2)^j
theorem cast_scale (j : ℕ) : ((scale j : ℚ):ℝ)=DyadicScales.scale j := by
  simp [scale,DyadicScales.scale]

theorem valid {q : Entry} (hit : q∈table cap) :
    (0<scale q.1 ∧ scale q.1<1/4) ∧ (0<scale q.2.1 ∧ scale q.2.1<1/4) := by
  have cond := (Finset.mem_filter.mp ((listed _ _).1 hit)).2
  have bound j (ge : 3≤j) : 0<scale j ∧ scale j<1/4 := by
    refine ⟨by dsimp [scale];positivity,?_⟩
    have h:=pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤1/2) (by norm_num : (1/2:ℚ)≤1) ge
    exact h.trans_lt (by norm_num)
  exact ⟨bound _ cond.1,bound _ (cond.1.trans cond.2.1)⟩

def p (raw : List Arc) (cap : ℕ) : Separate.Family (table cap).length :=
  fun i => baseSites raw (scale ((table cap).get i).1) (scale ((table cap).get i).2.1)
def c (raw : List Arc) (cap : ℕ) : Separate.Family (table cap).length :=
  fun i => baseCentres raw (scale ((table cap).get i).1) (scale ((table cap).get i).2.1)
def P (raw : List Arc) (cap : ℕ) :=
  Separate.records (Separate.radius (p raw cap) (c raw cap)) (p raw cap)
def S (raw : List Arc) (cap : ℕ) :=
  Separate.records (Separate.radius (p raw cap) (c raw cap)) (c raw cap)
def sites (raw : List Arc) (cap : ℕ) := CompletionTheorem.output (P raw cap) (S raw cap)

theorem actual {raw : List Arc} (degree : Degree raw) (simple : Simple raw) (planar : Planar raw) :
    ∃ D : Bars (names raw).length (encoded raw).length,
       RoutingInput.Represents D (encoded raw).get ∧ GridCellContactModel.Contacts D ∧
       (VisibilityOutline.centres D).length≤96643*((names raw).length+1)^3 ∧
       ∀ cap : ℕ, CompletionTheorem.Specification (P raw cap) (S raw cap) ∧
       ∀ i : Fin (table cap).length, ∀ a : Cells D,
       let q:=(table cap).get i
       Nonempty (GeometryLabels.Chart (sites raw cap)
         (GeometryAssembly.moveCell (Separate.radius (p raw cap) (c raw cap)) i
           (actualCell D (scale q.1) (scale q.2.1) a))) := by
  obtain ⟨D,rep,H,_,matchAll⟩:=common degree simple planar
  have q0 : 0<(1/8:ℚ) ∧ (1/8:ℚ)<1/4 := by norm_num
  have ref := (matchAll q0 q0).2.1
  obtain ⟨_,_,run⟩:=GridRawContactGeometry.contact_layout
  obtain ⟨r,eq,_,_,bound,_⟩:=run raw q0 q0 degree simple planar
  have cnt:=congrArg List.length ref
  simp only [baseCentres,eq,Option.map_some,Option.getD_some,List.length_map] at cnt
  refine ⟨D,rep,H,cnt ▸ bound,fun cap => ?_⟩
  let Q (i:Fin (table cap).length):=(table cap).get i
  have ok i:=valid ((table cap).get_mem i)
  have data i:=matchAll (ok i).1 (ok i).2
  have ready i : DrawingToCells.CompletionInput (p raw cap i) (c raw cap i) := (data i).2.2
  obtain ⟨_,_,complete⟩:=SingleAssembly.complete
  refine ⟨(complete _ _ ready).1,fun i a => ?_⟩
  let x:=actualCell D (scale (Q i).1) (scale (Q i).2.1) a
  have mem:=cell_mem D (scale (Q i).1) (scale (Q i).2.1) a
  apply GeometryAssembly.assembled ready i x (canonical_parameters _ (ok i).1 (ok i).2 _ mem)
  · change centre x.pos∈baseCentres _ _ _
    rw [(data i).2.1,←GridCellContactModel.centres_exact D (scale (Q i).1) (scale (Q i).2.1)]
    exact List.mem_map.mpr ⟨x,mem,rfl⟩
  · intro v hit
    change v∈baseSites _ _ _
    rw [(data i).1]
    exact List.mem_flatMap.mpr ⟨x,mem,hit⟩

end MostLikelyDelaunay.Enumerated
