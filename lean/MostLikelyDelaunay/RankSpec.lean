-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.LayoutRanks
import MostLikelyDelaunay.GridEdgeListProducer

namespace MostLikelyDelaunay.RankSpec
open GridInsertion LayoutRanks GridEdgeListProducer GridRealizer

def point (N : ℕ) (s : State ℕ) (v : ℕ) :=
  (4^N+4^(s.x v)-4^(s.birth v),4^N+4^(s.y v)-4^(s.birth v))

def kept (n N : ℕ) (s : State ℕ) (v : ℕ) :=
  if v<n then some (v,point N s v) else none

private theorem matching (n N : ℕ) (s : State ℕ) (vs : List ℕ) :
    (vs.zip (vs.map (point N s))).filter (fun e=>decide (e.1<n))=vs.filterMap (kept n N s) := by
  induction vs with
  | nil=>rfl
  | cons x xs ih=>by_cases h:x<n <;> simp [kept,h,ih]

theorem value (n : ℕ) (d : ℕ×ℕ) (active : List ℕ) (ps : List (Step ℕ))
    (anchors : ∀ p∈ps,p.left∈active ∧ p.right∈active) (cap : 2+ps.length≤active.length) :
    fromRemovals n d active ps=active.filterMap (kept n active.length ((State.init d.1 d.2).build ps)) := by
  let s:=(State.init d.1 d.2).build ps
  have small:=GridNamedCoordinateBits.finalSmall (State.init d.1 d.2) ps (GridNamedCoordinateBits.startSmall d.1 d.2)
  have time:s.time=2+ps.length:=small.2
  have ht (v : ℕ) : s.x v≤active.length ∧ s.y v≤active.length ∧ s.birth v≤active.length := by
    have hc:s.x v<s.time ∧ s.y v<s.time ∧ s.birth v<s.time:=small.1 v
    omega
  have rankmap : (GridDiskLabelTape.tapeAt active s).2.map Pipeline.extract=active.map (ranks s) := by
    simp [GridDiskLabelTape.tapeAt,GridDiskLabelTape.rowAt,Pipeline.extract,ranks,List.map_map,Function.comp_def]
  have tableval : (table active.length (active.map (ranks s))).val=active.map (point active.length s) := by
    rw [table_value _ _ (by intro v hv;obtain ⟨x,_,rfl⟩:=List.mem_map.mp hv;exact ht x)]
    simp [List.map_map,ranks,point,Function.comp_def]
  have calcval : (Pipeline.coords active.length ((d.1,d.2),active.map (fun i : ℕ=>(i:ℚ))) (ps.map GridDiskLabelTape.instr)).val=
      active.map (point active.length s) := by
    change (table active.length ((RankTape.run (Pipeline.initial.val _) _).val.2.map Pipeline.extract)).val=_
    rw [GridDiskLabelTape.initial,GridDiskLabelTape.run_at _ _ _ anchors]
    rw [show (GridDiskLabelTape.tapeAt active ((State.init d.1 d.2).build ps)).2.map Pipeline.extract=_ from rankmap,tableval]
  unfold fromRemovals
  dsimp only
  calc
    _ = (active.zip (Pipeline.coords active.length ((d.1,d.2),active.map (fun i : ℕ=>(i:ℚ))) (ps.map GridDiskLabelTape.instr)).val).filter
        (fun e=>decide (e.1<n)) := by
      apply congrArg (fun labels : List ℚ =>
        (active.zip (Pipeline.coords active.length ((d.1,d.2),labels) (ps.map GridDiskLabelTape.instr)).val).filter (fun e=>decide (e.1<n)))
      change (active.flatMap (fun i : ℕ=>[(i:ℚ)])).map id=active.map (fun i : ℕ=>(i:ℚ))
      suffices ∀ vs : List ℕ,(vs.flatMap (fun i : ℕ=>[(i:ℚ)])).map id=vs.map (fun i : ℕ=>(i:ℚ)) from this active
      intro vs
      induction vs with
      | nil=>rfl
      | cons v vs ih=>simpa only [List.flatMap_cons,List.singleton_append,List.map_cons,id_eq] using congrArg ((v:ℚ)::·) ih
    _ = _ := (congrArg (fun xs=> (active.zip xs).filter (fun e=>decide (e.1<n))) calcval).trans (matching ..)

end MostLikelyDelaunay.RankSpec
