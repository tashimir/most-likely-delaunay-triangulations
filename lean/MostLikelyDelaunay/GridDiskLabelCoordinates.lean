-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskLabelTape

namespace MostLikelyDelaunay.GridDiskLabelTape
open GridInsertion GridRealizer GridEdgeListProducer GridDiskPeel GridDiskStars GridContourPeeling
open BitGridInputRestore RoutingInput PlaneLayoutGrid

def ranksAt (active : List ℕ) (sp : active.Nodup) (s : State ℕ) (good : s.Good)
    (g : Edges active.length m) (allSeen : ∀ i, s.seen (active.get i))
    (allEdges : ∀ e,s.edge (active.get (g e).1) (active.get (g e).2))
    (bound : s.time≤active.length) : Ranks g :=
  let rank (j : Fin 3) (i : Fin active.length) :=
    if j=0 then s.x (active.get i) else if j=1 then s.y (active.get i) else s.birth (active.get i)
  let value (j i) := (⟨rank j i, by
    obtain ⟨hx,hy,hz⟩ := good.bound _ (allSeen i)
    dsimp only [rank]; split
    · exact hx.trans_le bound
    · split
      · exact hy.trans_le bound
      · exact hz.trans_le bound⟩ : Fin active.length)
  {rank := value
   vertex := by
     intro i j ne
     have diff : active.get j ≠ active.get i := fun eq => ne (sp.get_inj_iff.mp eq)
     rcases good.vertex_order (allSeen i) (allSeen j) diff with hx|hy|hz
     · exact ⟨0,hx.1⟩
     · exact ⟨1,hy.1⟩
     · exact ⟨2,hz.1⟩
   edge := by
     intro e j ha hb
     rcases good.edge_order (allEdges e) (allSeen j)
       (fun eq => ha (sp.get_inj_iff.mp eq)) (fun eq => hb (sp.get_inj_iff.mp eq)) with hx|hy|hz
     · exact ⟨0,hx⟩
     · exact ⟨1,hy⟩
     · exact ⟨2,hz⟩}

theorem extracted (active : List ℕ) (sp : active.Nodup) (s : State ℕ) (good : s.Good)
    (g : Edges active.length m) (allSeen : ∀ i,s.seen (active.get i))
    (allEdges : ∀ e,s.edge (active.get (g e).1) (active.get (g e).2))
    (bound : s.time≤active.length) :
    (tapeAt active s).2.map Pipeline.extract=rankTable (ranksAt active sp s good g allSeen allEdges bound) := by
  apply List.ext_getElem
  · simp [tapeAt,rankTable]
  · intro i h1 h2
    simp [tapeAt,rankTable,ranksAt,Pipeline.extract,rowAt]

theorem from_shell {active outer : List ℕ} {M : Mesh ℕ} {R : ℕ→List ℕ} {a b : ℕ}
    (D : Disk a b R active outer M) (out : Certified a b outer)
    (all : out.seen.Perm active) (cover : Represents out.edges (graph M.edges))
    (g : Edges active.length m)
    (edges : ∀ e,graph M.edges (active.get (g e).1) (active.get (g e).2))
    (noLoop : ∀ e,(g e).1≠(g e).2) (simple : ∀ i j,i≠j → g i≠g j ∧ g i≠(g j).swap)
    (original : ℕ) :
    ∃ ranks : Ranks g, meetsOnlyAtEnds (ranks.drawing noLoop) ∧
      fromRemovals original (a,b) active out.steps=
        (active.zip (List.ofFn (fun i => (ranks.coord i 0,ranks.coord i 1)))).filter
          (fun item => decide (item.1<original)) := by
  obtain ⟨legal,good,_,seen,kept,count⟩ := shelling_correct D.poles out.sound
  let s := (State.init a b).build out.steps
  have allSeen (i) : s.seen (active.get i) := (seen _).2 (all.mem_iff.mpr (active.get_mem i))
  have allEdges (e) : s.edge (active.get (g e).1) (active.get (g e).2) := by
    rcases (cover ..).1 (edges e) with one|other
    · exact (kept _ one).1
    · exact (kept _ other).2
  have bound : s.time≤active.length := (count.trans all.length_eq).le
  let ranks := ranksAt active D.labels s good g allSeen allEdges bound
  have verified := construct ranks noLoop simple
  refine ⟨ranks,verified.2.1,?_⟩
  have anchors (p) (hp : p∈out.steps) : p.left∈active ∧ p.right∈active := by
    have h := anchors_seen (State.init a b) out.steps (State.base a b D.poles) legal p hp
    exact ⟨all.mem_iff.mp ((seen _).1 h.1),all.mem_iff.mp ((seen _).1 h.2)⟩
  have coords : (Pipeline.coords active.length ((a,b),active.map (fun x : ℕ => (x:ℚ)))
      (out.steps.map instr)).val=List.ofFn (fun i => (ranks.coord i 0,ranks.coord i 1)) := by
    unfold Pipeline.coords
    dsimp only
    rw [initial,run_at active _ _ anchors]
    exact (congrArg (fun rows => (table active.length rows).val)
      (extracted active D.labels s good g allSeen allEdges bound)).trans verified.1
  unfold fromRemovals
  dsimp only
  rw [←coords]
  apply congrArg (fun labels : List ℚ =>
    (active.zip (Pipeline.coords active.length ((a,b),labels) (out.steps.map instr)).val).filter
      (fun item => decide (item.1<original)))
  change (active.flatMap (fun i : ℕ => [(i:ℚ)])).map id=active.map (fun i : ℕ => (i:ℚ))
  suffices ∀ xs : List ℕ, (xs.flatMap (fun i : ℕ => [(i:ℚ)])).map id=xs.map (fun i : ℕ => (i:ℚ)) from this active
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.flatMap_cons,List.singleton_append,List.map_cons,id_eq] using congrArg ((x:ℚ)::·) ih

end MostLikelyDelaunay.GridDiskLabelTape
