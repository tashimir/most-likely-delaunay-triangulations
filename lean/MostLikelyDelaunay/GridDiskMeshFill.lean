-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskDualConnected

namespace MostLikelyDelaunay.GridDiskMeshGraph
open GridDiskStars GridDiskCycleColours GridDiskWalkColours GridDiskDualConnected

variable {V : Type} [DecidableEq V] (M : Mesh V)

abbrev Face := Option {f : Finset V // f∈M.faces}

theorem mesh_fill (seed : Vertex M) (sides : Edge M → Face M × Face M)
    (stars : ∀ v,∃ x ls,((data M).star v).Perm ls ∧ Flanks sides x ls x)
    (live : ∀ f,∃ e, f=(sides e).1 ∨ f=(sides e).2) {v es}
    (walk : Trail (data M) v es v) : ∃ c,jump sides c=mark es := by
  classical
  choose base ls perm rings using stars
  let G : GraphData (Vertex M) (Edge M) := {
    ends := (data M).ends,star := ls,
    nodup := fun v => (perm v).nodup_iff.1 ((data M).nodup v),
    atVertex := fun v e => (perm v).mem_iff.symm.trans ((data M).atVertex v e),
    uniqueEdge := (data M).uniqueEdge }
  have move {a b route} (p : Trail (data M) a route b) : Trail G a route b := by
    induction p with
    | stop => exact .stop _
    | cons ends ne _ ih => exact .cons ends ne ih
  have euler : Fintype.card (Vertex M)+Fintype.card (Face M)=Fintype.card (Edge M)+2 := by
    change Fintype.card (↥M.vertices)+Fintype.card (Option (↥M.faces))=Fintype.card (↥M.edges)+2
    simp only [Fintype.card_option,Fintype.card_coe]
    have := M.euler; omega
  apply GridDiskFill.fill G (underlying M) (connected M seed) (represented M) sides none
    (fun v => ⟨base v,rings v⟩) _ euler (move walk)
  exact via_stars (data M) sides (underlying M) (connected M seed) (fun a b => (represented M a b).1) (fun v => ⟨base v,ls v,perm v,rings v⟩) live

end MostLikelyDelaunay.GridDiskMeshGraph
