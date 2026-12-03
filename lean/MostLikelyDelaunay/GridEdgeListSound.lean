-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridEdgeListProducer

namespace MostLikelyDelaunay.GridEdgeListProducer

open PlaneEmbeddingForest PlaneLayoutGrid

def rawLabels (es : List (Port n)) := es.map (fun e => (e.1.val,e.2.val))

private theorem bounded_labels (n : ℕ) (rs : List Arc) {es : List (Port n)} (h : bounded n rs=some es) :
    rawLabels es=rs := by
  induction rs generalizing es with
  | nil => change some []=some es at h; cases h; rfl
  | cons e rs ih =>
    by_cases hb : e.1<n ∧ e.2<n
    · cases h' : bounded n rs with
      | none => simp [bounded,hb,h'] at h
      | some rest =>
        simp [bounded,hb,h'] at h
        subst es
        exact congrArg (e :: ·) (ih h')
    · simp [bounded,hb] at h

theorem raw_sound (raw : List Arc) (xs : List Coord) (success : fromEdges raw=some xs) :
    ∃ (es : List (Port (bound raw))) (P : GridInput (bound raw) es.length),
      rawLabels es=raw ∧ P.g=es.get ∧ xs=List.ofFn (fun v => (P.x v,P.y v)) ∧ meetsOnlyAtEnds P := by
  unfold fromEdges at success
  cases h : bounded (bound raw) raw with
  | none => simp [h] at success
  | some es =>
    cases k : compute es with
    | none => simp [h,k] at success
    | some out =>
      simp [h,k] at success
      exact ⟨es,out.grid,bounded_labels _ _ h,out.labels,success.symm,out.planar⟩

theorem accepted_completion :
    ∃ C k : ℕ, ∀ {n} (es : List (Port n)) (out : Output es), compute es=some out →
    RoutingInput.Cubic es.get → ∀ {t u : ℚ}, (0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
    let x := PlaneLayoutGridTables.input out.grid
    let r := PlaneLayoutFromGrid.run n es.length x t u
    DrawingToCells.CompletionInput r.val.1 r.val.2 ∧ CompletionTheorem.Specification r.val.1 r.val.2 ∧
    r.val.2.length≤96643*(n+1)^3 ∧ r.cost+CompletionTheorem.bitTime r.val.1 r.val.2≤
      C*(PlaneLayoutFromGrid.size x t u+1)^k := by
  obtain ⟨c,k,main⟩ := PlaneLayoutFromGrid.construct
  exact ⟨c,k,fun {n} es out _ degree {_ _} ht hu =>
    main out.grid out.planar (out.labels ▸ degree) ht hu⟩

end MostLikelyDelaunay.GridEdgeListProducer
