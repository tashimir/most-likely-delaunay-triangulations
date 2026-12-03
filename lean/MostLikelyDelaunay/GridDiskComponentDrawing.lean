-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskLabelCoordinates
import MostLikelyDelaunay.GridCheckExact

namespace MostLikelyDelaunay.GridDiskLabelTape
open GridRealizer GridEdgeListProducer GridDiskPeel GridDiskStars GridContourPeeling
open RoutingInput PlaneLayoutGrid

private def retained (original : ℕ) (active : List ℕ) (xy : Fin active.length → Coord) :=
  (active.zip (List.ofFn xy)).filter (fun p => decide (p.1<original))

private theorem retained_mem {active : List ℕ} (xy : Fin active.length → Coord) {n k : ℕ} {p : Coord} :
    (k,p)∈retained n active xy ↔ k<n ∧ ∃ i : Fin active.length,active.get i=k ∧ xy i=p := by
  simp only [retained,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hit,lt⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hit
    have small := List.lt_length_left_of_zip hi
    rw [List.getElem_zip,List.getElem_ofFn] at eq
    exact ⟨lt,⟨i,small⟩,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · rintro ⟨lt,⟨i,ik,ip⟩⟩
    refine ⟨List.mem_iff_getElem.mpr ⟨i.val,by simp,?_⟩,lt⟩
    simp only [List.getElem_zip,List.getElem_ofFn]
    exact Prod.ext ik ip

private theorem retained_lookup {active : List ℕ} (sp : active.Nodup) (xy : Fin active.length → Coord)
    (i : Fin active.length) {n} (keep : active.get i<n) :
    (retained n active xy).lookup (active.get i)=some (xy i) := by
  have hit := (retained_mem xy).2 ⟨keep,i,rfl,rfl⟩
  cases eq : (retained n active xy).lookup (active.get i) with
  | none =>
    have fail := (List.lookup_eq_none_iff.mp eq) _ hit
    simp at fail
  | some val =>
    obtain ⟨before,after,split,_⟩ := List.lookup_eq_some_iff.mp eq
    have found : (active.get i,val)∈retained n active xy := by rw [split]; simp
    obtain ⟨_,j,same,key⟩ := (retained_mem xy).1 found
    have ji := sp.get_inj_iff.mp same
    subst j; exact congrArg some key.symm

theorem component_drawing {n : ℕ} (rs : Rotation) (d : Arc) (head : (arcRows rs).head?=some d)
    (active : List ℕ) (R : ℕ→List ℕ) (tip : ℕ) (assembled : collar n rs d=(active,R,tip))
    (nc : Noncrossing d.1 d.2 R) {M : Mesh ℕ} (D : Disk d.1 d.2 R active [d.1,tip,d.2] M)
    (g : Edges active.length m)
    (edges : ∀ e,graph M.edges (active.get (g e).1) (active.get (g e).2))
    (noLoop : ∀ e,(g e).1≠(g e).2) (simple : ∀ i j,i≠j → g i≠g j ∧ g i≠(g j).swap) :
    ∃ (rows : List (ℕ×Coord)) (r : Ranks g), component n rs=some rows ∧
      GridDrawingCheck.check (r.drawing noLoop)=true ∧
      (∀ k p,(k,p)∈rows ↔ k<n ∧ ∃ i : Fin active.length,active.get i=k ∧ (r.coord i 0,r.coord i 1)=p) ∧
      ∀ i : Fin active.length,active.get i<n → rows.lookup (active.get i)=some (r.coord i 0,r.coord i 1) := by
  obtain ⟨out,exec,all,cover⟩ := D.peel_at_length nc
  obtain ⟨r,plane,rowsEq⟩ := from_shell D out all cover g edges noLoop simple n
  refine ⟨fromRemovals n d active out.steps,r,?_,(GridDrawingCheck.exact_check _).2 plane,?_,?_⟩
  · unfold component
    rw [head]
    dsimp only [Bind.bind,Option.bind]
    rw [assembled]
    dsimp only
    rw [exec]
    rfl
  · intro k p; rw [rowsEq]; exact retained_mem _
  · intro i keep; rw [rowsEq]; exact retained_lookup D.labels _ i keep

end MostLikelyDelaunay.GridDiskLabelTape
