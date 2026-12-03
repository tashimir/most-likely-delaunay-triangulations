-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PreparedContours
import MostLikelyDelaunay.DrawingToCells
import MostLikelyDelaunay.RoutePreparationInput
import MostLikelyDelaunay.RouteWordSetup
import MostLikelyDelaunay.OrthogonalSweepTables
import MostLikelyDelaunay.CellRealizationTangency

namespace MostLikelyDelaunay.ContactLayoutFromDrawing

open FaceCost BitArithmeticWords GridCurves OrthogonalVisibility RoutingInput DrawingToCells
open OrthogonalSweep

abbrev Tables := OrthogonalCost.Input × List (ℕ × ℕ)

def endpoints {n m} (D : Bars n m) := List.ofFn fun e => ((D.low e).val,(D.high e).val)

def fromTables (n m : ℕ) (raw : Tables) (t t' : ℚ) : Meter (List Point × List Point) :=
  let setup := RouteWordSetup.run n m
  let cols := OrthogonalCost.normalize.val raw.1
  let prep := RoutePreparation.fromColumns setup.val.1 cols raw.2
  let paths := PreparedContours.fromPrepared setup.val.2 prep.val
  let frames := (paths.val,(t,t'))
  let cells := CycleRecordCost.records.val frames
  ⟨CellRealizationCost.construction.val cells,
    setup.cost+OrthogonalCost.normalize.cost raw.1+prep.cost+paths.cost+CycleRecordCost.records.cost frames+
      CellRealizationCost.construction.cost cells⟩

def runDrawing {n m} (D : Bars n m) := fromTables n m (OrthogonalCost.data D,endpoints D)

theorem evaluated {n m} (D : Bars n m) (cubic : VisibilityOutline.DegreeThree D) (t t' : ℚ) :
    (runDrawing D t t').val=cellsAndCentres D t t' ∧
    (runDrawing D t t').cost+
      CompletionTheorem.bitTime (runDrawing D t t').val.1 (runDrawing D t t').val.2 =
      (RouteWordSetup.run n m).cost+((RoutePreparation.afterNormalization D).cost+downstreamTime D t t') := by
  have tr : PreparedContours.fromPrepared (OutlineCost.word (bound n m+20))
        (RoutePreparation.afterNormalization D).val=GroupedContours.run D := by
    rw [(RoutePreparation.from_normalized D).1]; exact PreparedContours.prepared_run D cubic
  simp only [runDrawing,fromTables,(RouteWordSetup.setup n m).1]
  change (let path := PreparedContours.fromPrepared (OutlineCost.word (bound n m+20))
            (RoutePreparation.afterNormalization D).val; _) ∧ _
  unfold cellsAndCentres downstreamTime frameInput
  dsimp only; unfold RoutePreparation.afterNormalization at tr; unfold endpoints
  rw [tr]
  exact ⟨rfl,by unfold RoutePreparation.afterNormalization; omega⟩

theorem from_drawing : ∃ C k : ℕ, ∀ {n m} (G : Edges n m) (D : Bars n m),
    Represents D G → Cubic G → Clear D → ∀ {t t' : ℚ}, (0<t ∧ t<1/4) → (0<t' ∧ t'<1/4) →
    let r := runDrawing D t t'
    CompletionInput r.val.1 r.val.2 ∧ CompletionTheorem.Specification r.val.1 r.val.2 ∧
      r.val.2.length≤96643*(n+1)^3 ∧
      r.cost+CompletionTheorem.bitTime r.val.1 r.val.2≤C*(encodingSize D t t'+1)^k := by
  obtain ⟨a,i,post⟩ := downstream_polynomial
  obtain ⟨b,j,init⟩ := RouteWordSetup.polynomial
  refine ⟨b+(1100000000+a),max j (max 4 i),fun {n m} G D same cubic clear {t t'} ht ht' => ?_⟩
  have deg := degree_preserved same cubic
  obtain ⟨value,time⟩ := evaluated D deg t t'
  have geom := drawing_to_cells G D same cubic clear ht ht'
  dsimp only at geom
  have count : (cellsAndCentres D t t').2.length≤96643*(n+1)^3 := by
    rw [actual_sites D deg]; simp only [CellRealization.centres,List.length_map]
    have h := congrArg List.length (CycleRecords.positions (LayoutBitBound.cycles D)
      (LayoutBitBound.bridges D) t t')
    simp only [List.length_map] at h
    refine h.le.trans ?_
    simpa [VisibilityOutline.centres,BarOutline.allCentres,LayoutBitBound.cycles,LayoutBitBound.bridges,
      List.flatMap_def,List.map_ofFn,Function.comp_def] using VisibilityOutline.cubic_output D deg
  refine ⟨value ▸ geom.1,value ▸ geom.2,value ▸ count,time.le.trans ?_⟩
  let L := encodingSize D t t'+1
  have pos : 0<L := Nat.succ_pos _
  have nn : n+1≤L := by dsimp [L,encodingSize]; omega
  have pre := (RoutePreparation.polynomial_from_columns D deg).trans
    (Nat.mul_le_mul_left 1100000000 (Nat.pow_le_pow_left nn 4))
  have rest := post D t t' deg clear ht ht'
  have dim : n+m+2≤L := by dsimp [L,encodingSize]; omega
  have setup := (init n m).trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_left dim j))
  let e := max j (max 4 i)
  have le₁ : j≤e := le_max_left ..
  have le₂ : 4≤e := le_trans (le_max_left ..) (le_max_right ..)
  have le₃ : i≤e := le_trans (le_max_right ..) (le_max_right ..)
  rw [Nat.add_mul b (1100000000+a),Nat.add_mul 1100000000 a]
  exact Nat.add_le_add (setup.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos le₁)))
    (Nat.add_le_add (pre.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos le₂)))
      (rest.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos le₃))))

def runSweep {n m} (S : Schedule n m) (t t' : ℚ) : Meter (List Point × List Point) :=
  let tab := OrthogonalSweepTables.run S
  let run := fromTables n m (tab.val.1,tab.val.2.map fun (e : Fin n × Fin n) => (e.1.val,e.2.val)) t t'
  ⟨run.val,tab.cost+((m+1)*(8*(n+m+2)))+run.cost⟩

theorem sweep_value {n m} {G : Edges n m} {S : Schedule n m} (hs : Scheduled S G) (t t' : ℚ) :
    (runSweep S t t').val=(runDrawing (drawing S) t t').val ∧
      (runSweep S t t').cost=(OrthogonalSweepTables.run S).cost+((m+1)*(8*(n+m+2)))+(runDrawing (drawing S) t t').cost := by
  simp only [runSweep,(OrthogonalSweepTables.run_exact hs).1,List.map_ofFn,Function.comp_def]
  exact ⟨rfl,rfl⟩

end MostLikelyDelaunay.ContactLayoutFromDrawing
