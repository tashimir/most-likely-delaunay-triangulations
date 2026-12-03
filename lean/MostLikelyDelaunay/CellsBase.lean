-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.CapSize
import MostLikelyDelaunay.GeometryMarkedBits

namespace MostLikelyDelaunay.CellsBase
open GridCurves GridSparsePipeline GridSparseLabels GridSparseLabelBits BitArithmeticWords
open GridEdgeListProducer GridSparseTableBits SingleConstruction FaceCost

set_option maxHeartbeats 600000
attribute [local irreducible] CompletionTheorem.bitTime GridDrawingCheckBits.program PlaneLayoutFromGrid.run
  GridSparseLabelBits.compress GridSparsePipeline.validate GridDiskDenseBitTime.run

abbrev Row := List Point × List Point

private theorem finish_read (ds : List ℕ) (ps es : List Coord) (t u : ℚ) (r : Result)
    (h : (finish ds ps es t u).val=some r) :
    CompletionTheorem.bitTime r.sites r.cells ≤ (finish ds ps es t u).cost := by
  by_cases ok : GridDrawingCheckBits.program.val (data ps es).val=true
  · simp only [finish,ok,ite_true,Option.some.injEq] at h
    subst r
    simp only [finish,ok,ite_true]
    omega
  · simp [finish,ok] at h

private theorem dispatch_read (draw : Drawer) (ds : List ℕ) (ns : List Arc) (c : ℕ)
    (t u : ℚ) (r : Result) (h : (dispatch draw ds ns c t u).val=some r) :
    CompletionTheorem.bitTime r.sites r.cells ≤ (dispatch draw ds ns c t u).cost := by
  cases e : (validate ds.length ns).val with
  | none => simp [dispatch,e] at h
  | some es =>
    cases f : (draw ds.length es).val with
    | none => simp [dispatch,e,f] at h
    | some ps =>
      simp only [dispatch,e,f] at h ⊢
      exact (finish_read _ _ _ _ _ r h).trans (by omega)

def physical (raw : List Arc) (t u : ℚ) : Meter Row :=
  let z := GridSparseEndToEnd.construct raw t u
  match z.val with
  | none => ⟨([],[]),z.cost+2⟩
  | some r => ⟨(r.sites,r.cells), z.cost+width (r.sites,r.cells)+2⟩

theorem value (raw : List Arc) (t u : ℚ) :
    (physical raw t u).val=(baseSites raw t u,baseCentres raw t u) := by
  cases e : (GridSparseEndToEnd.construct raw t u).val <;> simp [physical,baseSites,baseCentres,e]

theorem polynomial : ∃ C k : ℕ,∀ raw : List Arc,∀ {t u : ℚ},(0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
    Degree raw → Simple raw → Planar raw →
    width (physical raw t u).val+(physical raw t u).cost≤C*(inputSize raw t u+1)^k := by
  obtain ⟨C,k,work⟩:=GridSparseEndToEnd.contact_layout_and_completion
  refine ⟨7*C+4,k,?_⟩
  intro raw t u ht hu hd hs hp
  obtain ⟨r,ok,_,time⟩:=work raw ht hu hd hs hp
  have localTime := dispatch_read (fun _ es => GridDiskDenseBitTime.run es)
    (compress raw).val.1 (compress raw).val.2 (compress raw).cost t u r ok
  change CompletionTheorem.bitTime r.sites r.cells≤(GridSparseEndToEnd.construct raw t u).cost at localTime
  have read : CompletionBudget.inputBits r.sites r.cells≤CompletionTheorem.bitTime r.sites r.cells := by
    unfold CompletionTheorem.bitTime; omega
  have wide:=CompletionBudget.encoded_width r.sites r.cells
  have one : 1≤(inputSize raw t u+1)^k := Nat.one_le_pow _ _ (by omega)
  simp only [physical,ok]
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end MostLikelyDelaunay.CellsBase
