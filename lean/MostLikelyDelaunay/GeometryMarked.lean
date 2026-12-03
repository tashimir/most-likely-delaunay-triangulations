-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GeometryFieldCost
import MostLikelyDelaunay.ProbabilityLocality
import MostLikelyDelaunay.CandidateTemplate

set_option maxHeartbeats 1200000

namespace MostLikelyDelaunay.GeometryMarked
open CandidateTemplate Enumerated Probability GeometryFields
open GeometryFieldCost GeometryLabels

variable {raw : List GridEdgeListProducer.Arc} (A : Template raw)

abbrev V := Fin (GridSparseLabels.names raw).length

def markedCell (v : V (raw:=raw)) : Cells A.D := .inl ⟨v,marked A.D A.contacts v⟩
def markedSlot (v : V (raw:=raw)) : Slots A.D := .inr (.inl ⟨v,marked A.D A.contacts v⟩)
def record (b : Block cap) (v : V (raw:=raw)) : Mark := (cell A b (markedCell A v),field b)

def marks (cap : ℕ) : List Mark := (List.ofFn (id : Block cap → _)).flatMap fun b =>
  List.ofFn (record A b)

theorem in_marks (cap : ℕ) (m : Mark) :
    m∈marks A cap ↔ ∃ (b : Block cap) (v : V (raw:=raw)),record A b v=m := by
  simp [marks]

theorem key (b : Block cap) (v : V (raw:=raw)) :
    (Enumerated.sites raw cap).get (label A b (markedSlot A v))=(row (record A b v).1 (record A b v).2).1 := by
  have h:=global_reads A.D A.contacts (@t cap) u (p raw cap) (c raw cap) (base A) (ready A) (chart A) b (markedCell A v) 3
  change label A b (markedSlot A v)=(chart A b (markedCell A v)).vertex 3 at h
  rw [h]
  exact (chart A b (markedCell A v)).reads 3

theorem ray_translation {k : ℕ} (r : ℕ) (b : Fin k) (c : CellRealization.Cell) (i : Fin 4) :
    rayQ (GeometryAssembly.moveCell r b c) i=rayQ c i := by
  unfold rayQ
  rw [moved_site,GeometryAssembly.cen]
  apply Prod.ext
  · change (_+_)-(_+_)=(site c i).1-(CellRealization.centre c.pos).1; ring
  · rfl

theorem value (b : Block cap) (v : V (raw:=raw)) :
    globalOffset A.contacts t u field (label A) (label A b (markedSlot A v))=
      (row (record A b v).1 (record A b v).2).2 := by
  rw [on_label _ _ _ _ _ (distinct A cap)]
  change (if marked A.D A.contacts v=marked A.D A.contacts v then field b else 0) • _ =
    field b • rayQ (GeometryAssembly.moveCell _ b _) 3
  simp only [ite_true,ray_translation]; rfl

theorem zero_else (j : Label (Enumerated.sites raw cap))
    (none : ∀ (b : Block cap) (v : V (raw:=raw)),label A b (markedSlot A v)≠j) :
    globalOffset A.contacts t u field (label A) j=0 := by
  unfold globalOffset
  apply Finset.sum_eq_zero
  intro pair _
  rcases pair with ⟨b,s⟩
  split
  · rename_i hit
    rcases s with (q|q)|(q|(e|e))
    · simp [offset,amount]
    · simp [offset,amount]
    · rcases q with ⟨v,i⟩
      by_cases mark : i=marked A.D A.contacts v
      · subst i; exact False.elim (none b v hit)
      · simp [offset,amount,mark]
    · simp [offset,amount]
    · simp [offset,amount]
  · rfl

private theorem lookup_eq (rs : List Row) (p a : GridCurves.Point)
    (matchVal : ∀ r∈rs,p=r.1 → r.2=a)
    (noMatch : (∀ r∈rs,p≠r.1) → a=0) : lookup rs p=a := by
  unfold lookup
  cases h : rs.find? (fun r => decide (p=r.1)) with
  | none =>
    have v:=List.find?_eq_none.mp h
    exact (noMatch (fun r hr eq => v r hr (decide_eq_true eq))).symm
  | some r =>
    have test : (fun r : Row => decide (p=r.1)) r=true := List.find?_some (p:=fun r : Row => decide (p=r.1)) h
    exact matchVal r (List.mem_of_find?_eq_some h) (of_decide_eq_true test)

theorem entry (j : Label (Enumerated.sites raw cap)) :
    lookup ((marks A cap).map (fun m => row m.1 m.2)) ((Enumerated.sites raw cap).get j)=
      globalOffset A.contacts t u field (label A) j := by
  apply lookup_eq
  · intro r mem eq
    obtain ⟨_,inRow,rfl⟩:=List.mem_map.mp mem
    obtain ⟨b,v,rfl⟩:=(in_marks A cap _).mp inRow
    have equal := (List.Nodup.get_inj_iff (spec A cap).1).mp (eq.trans (key A b v).symm)
    exact equal.symm ▸ (value A b v).symm
  · intro noMatch
    apply zero_else
    intro b v hit
    exact noMatch _ (List.mem_map.mpr ⟨_,(in_marks A cap _).mpr ⟨b,v,rfl⟩,rfl⟩) (hit ▸ key A b v)

theorem computed (cap : ℕ) (σ : ℚ) (j : Label (Enumerated.sites raw cap)) :
    (code.val (Enumerated.sites raw cap,marks A cap,σ))[j.val]?=
      some ((Enumerated.sites raw cap).get j+σ • globalOffset A.contacts t u field (label A) j) := by
  rw [evaluated,List.getElem?_map,List.getElem?_eq_getElem j.isLt,Option.map_some]
  exact congrArg (fun o => some ((Enumerated.sites raw cap).get j+σ • o)) (entry A j)

end MostLikelyDelaunay.GeometryMarked
