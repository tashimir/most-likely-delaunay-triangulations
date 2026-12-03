-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GroupedContours
import MostLikelyDelaunay.CellRealizationCanonical
import MostLikelyDelaunay.OrthogonalCost

namespace MostLikelyDelaunay.DrawingToCells

open GridCurves RationalClearance VoronoiSegment FaceCost CellRealization
open OrthogonalVisibility RoutingInput

def encodingSize {n m : ℕ} (D : Bars n m) (t t' : ℚ) :=
  width (OrthogonalCost.data D)+width (List.ofFn (fun e => (((D.low e).val:ℚ),((D.high e).val:ℚ))))+
    width t+width t'+n+m+1

def frameInput {n m : ℕ} (D : Bars n m) (t t' : ℚ) : CycleRecordCost.Input :=
  ((GroupedContours.run D).val,(t,t'))

theorem frame_input_exact {n m : ℕ} (D : Bars n m) (cubic : VisibilityOutline.DegreeThree D) (t t' : ℚ) :
    frameInput D t t'=LayoutBitBound.data D t t' := by
  unfold frameInput LayoutBitBound.data; rw [(GroupedContours.exact_layout D cubic).1]

theorem actual_records {n m : ℕ} (D : Bars n m) (cubic : VisibilityOutline.DegreeThree D) (t t' : ℚ) :
    CycleRecordCost.records.val (frameInput D t t')=records D t t' := by
  rw [frame_input_exact D cubic]; exact CycleRecordCost.records_exact ..

def cellsAndCentres {n m : ℕ} (D : Bars n m) (t t' : ℚ) :=
  CellRealizationCost.construction.val (CycleRecordCost.records.val (frameInput D t t'))

theorem actual_sites {n m : ℕ} (D : Bars n m) (cubic : VisibilityOutline.DegreeThree D) (t t' : ℚ) :
    cellsAndCentres D t t'=(allSites (records D t t'),centres (records D t t')) := by
  rw [cellsAndCentres,actual_records D cubic]; exact CellRealizationCost.construction_value ..

def CompletionInput (ps cs : List Point) : Prop :=
  (∀ u∈cs.toFinset,∀ v∈cs.toFinset,u≠v → 4≤sq u v) ∧
  (∀ c∈cs.toFinset,∀ x∈ps.toFinset,1≤sq x c) ∧
  (∀ x∈ps.toFinset,∃ c∈cs.toFinset,sq x c=1) ∧
  (∀ c∈cs.toFinset,(ps.toFinset.filter (fun x => sq x c=1)).card=4)

theorem drawing_to_cells {n m : ℕ} (G : Edges n m) (D : Bars n m)
    (same : Represents D G) (cubic : Cubic G) (clear : Clear D)
    {t t' : ℚ} (ht : 0<t ∧ t<1/4) (ht' : 0<t' ∧ t'<1/4) :
    let (ps,cs) := cellsAndCentres D t t'
    CompletionInput ps cs ∧ CompletionTheorem.Specification ps cs := by
  rw [actual_sites D (degree_preserved same cubic)]
  have r := canonical_routed D clear t t'
  have p := canonical_parameters D ht ht'
  exact ⟨⟨fun _ h _ h' ne => centres_sep _ h h' ne,fun _ h _ h' => discs_empty _ h h',
    fun _ h => sites_covered _ h,fun _ h => four_on_each r p h⟩,canonical_completion D clear ht ht'⟩

def downstreamTime {n m : ℕ} (D : Bars n m) (t t' : ℚ) :=
  let x := frameInput D t t'
  let cs := CycleRecordCost.records.val x
  let z := CellRealizationCost.construction.val cs
  OrthogonalCost.normalize.cost (OrthogonalCost.data D)+(GroupedContours.run D).cost+
    CycleRecordCost.records.cost x + (CellRealizationCost.construction.cost cs+CompletionTheorem.bitTime z.1 z.2)

theorem downstream_polynomial : ∃ C k : ℕ, ∀ {n m : ℕ} (D : Bars n m) (t t' : ℚ),
    VisibilityOutline.DegreeThree D → Clear D → (0<t ∧ t<1/4) → (0<t' ∧ t'<1/4) →
    downstreamTime D t t' ≤ C*(encodingSize D t t'+1)^k := by
  obtain ⟨a,i,walk⟩ := VisibilityWalkCost.enumeration_polynomial
  obtain ⟨b,j,geometry⟩ := CellRealizationCost.construct_and_complete
  let one : P := .plus .var (.k 1)
  let powP : ℕ → P → P := fun k x => Nat.rec (.k 1) (fun _ p => P.times p x) k
  have powValue (k : ℕ) (x : P) (N : ℕ) : (powP k x).atN N=(x.atN N)^k := by
    induction k with
    | zero => simp [powP,P.atN]
    | succ k ih => change (powP k x).atN N*x.atN N=_; rw [ih,pow_succ]
  let frames : P := .comp CycleRecordCost.records.cap LayoutBitBound.dataP
  let wire : P := .plus (.times (.k 8) frames) (.k 1)
  let total : P := .plus (.plus (.plus OrthogonalCost.normalize.cap (.times (.k a) (powP i one))) frames)
    (.times (.k b) (powP j wire))
  obtain ⟨C,k,budget⟩ := total.power
  refine ⟨C,k,fun {n m} D t t' cubic clear ht ht' => le_trans ?_ (budget _)⟩
  let N := encodingSize D t t'
  let x := frameInput D t t'
  let cs := CycleRecordCost.records.val x
  have ix : n+width t+width t'≤N := by dsimp [N,encodingSize]; omega
  have dn : width (OrthogonalCost.data D)≤N := by dsimp [N,encodingSize]; omega
  have nc := (Nat.le_add_right n (width t)).trans ((Nat.le_add_right _ (width t')).trans ix)
  have sx : width x≤LayoutBitBound.dataP.atN N := by
    rw [show x=LayoutBitBound.data D t t' from frame_input_exact D cubic t t']
    exact (LayoutBitBound.data_bound D cubic t t').trans (LayoutBitBound.dataP.monotone ix)
  have walkTime : (GroupedContours.run D).cost≤a*(N+1)^i := by
    rw [(GroupedContours.exact_layout D cubic).2]
    exact (walk D cubic).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.add_le_add_right nc 1) i))
  have normTime : OrthogonalCost.normalize.cost (OrthogonalCost.data D)≤OrthogonalCost.normalize.cap.atN N :=
    (Nat.le_add_left ..).trans ((OrthogonalCost.normalize.valid _).trans (OrthogonalCost.normalize.cap.monotone dn))
  have f : width cs+CycleRecordCost.records.cost x≤frames.atN N :=
    (CycleRecordCost.records.valid x).trans (CycleRecordCost.records.cap.monotone sx)
  have wireSize : CellRealizationCost.tapeLength cs+1≤wire.atN N := by
    have := LayoutBitBound.tape_width cs; change _ ≤ 8*frames.atN N+1; omega
  have ev : cs=records D t t' := actual_records D cubic t t'
  have geom := (geometry cs (ev ▸ canonical_routed D clear t t') (ev ▸ canonical_parameters D ht ht')).2
  have gs := geom.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_left wireSize j))
  change _ ≤ ((OrthogonalCost.normalize.cap.atN N+a*(powP i one).atN N)+frames.atN N)+b*(powP j wire).atN N
  rw [powValue,powValue]
  change _ ≤ ((OrthogonalCost.normalize.cap.atN N+a*(N+1)^i)+frames.atN N)+b*(wire.atN N)^j
  change OrthogonalCost.normalize.cost _ + (GroupedContours.run D).cost + CycleRecordCost.records.cost x +
    (CellRealizationCost.construction.cost cs + CompletionTheorem.bitTime (CellRealizationCost.construction.val cs).1
      (CellRealizationCost.construction.val cs).2) ≤ _
  rw [CellRealizationCost.construction_value]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add normTime walkTime) ((Nat.le_add_left ..).trans f)) gs

end MostLikelyDelaunay.DrawingToCells
