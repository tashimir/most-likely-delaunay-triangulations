-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskMeshFill
import MostLikelyDelaunay.GridDiskDualSides

namespace MostLikelyDelaunay.GridDiskMeshGraph
open GridDiskStars GridDiskCycleColours GridDiskWalkColours

variable {V : Type} [DecidableEq V] (M : Mesh V)

def restrictFace : FaceID V → Face M
  | none => none
  | some f => if h : f∈M.faces then some ⟨f,h⟩ else none

noncomputable def physicalSides (e : Edge M) : Face M × Face M :=
  let p := edgeSides M.faces e.val
  (restrictFace M p.1,restrictFace M p.2)

theorem lift_flanks {ls : List (Edge M)} {x y : FaceID V}
    (h : Flanks (edgeSides M.faces) x (ls.map Subtype.val) y) :
    Flanks (physicalSides M) (restrictFace M x) ls (restrictFace M y) := by
  induction ls generalizing x with
  | nil => change x=y at h; subst y; rfl
  | cons e ls ih =>
    obtain ⟨z,step,tail⟩ := h
    refine ⟨restrictFace M z,?_,ih tail⟩
    rcases step with eq|eq
    · exact Or.inl (by simp [physicalSides,eq])
    · exact Or.inr (by simp [physicalSides,eq])

private theorem picked {A : Finset (FaceID V)} (two : A.card=2) {f : FaceID V} (mem : f∈A) :
    f=(pairOf A).1 ∨ f=(pairOf A).2 := by
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp two
  rcases pairOf_two ne with eq|eq <;> rw [eq] <;> simpa [or_comm] using mem

private theorem sides_two {e : Edge M} (has : 0<(onEdge M.faces e.val).card)
    (bound : (onEdge M.faces e.val).card≤2) : (sideSet M.faces e.val).card=2 := by
  classical
  let fs := onEdge M.faces e.val
  have card : (fs.image some).card=fs.card := Finset.card_image_of_injective _ (Option.some_injective _)
  have h : fs.card=1 ∨ fs.card=2 := by dsimp only [fs]; omega
  have away : none∉fs.image some := by simp
  change (if fs.card=1 then insert none (fs.image some) else fs.image some).card=2
  rcases h with h|h <;> simp [h,Finset.card_insert_of_notMem away,card]

theorem every_face (boundary : ∃ e : Edge M,(onEdge M.faces e.val).card=1)
    (atMost : ∀ e : Edge M,(onEdge M.faces e.val).card≤2) :
    ∀ f : Face M,∃ e, f=(physicalSides M e).1 ∨ f=(physicalSides M e).2 := by
  intro f
  cases f with
  | none =>
    obtain ⟨e,one⟩ := boundary
    have p := picked (sides_two M (e:=e) (by omega) (atMost e))
      (show none∈sideSet M.faces e.val by simp [sideSet,one])
    exact ⟨e,p.imp (congrArg (restrictFace M)) (congrArg (restrictFace M))⟩
  | some f =>
    have big : 1<f.val.card := by rw [M.faceSize _ f.property]; decide
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp big
    let e : Edge M := ⟨{x,y},M.closed _ f.property _ hx _ hy ne⟩
    have hit : f.val∈onEdge M.faces e.val := by
      change f.val∈M.faces.filter _
      exact Finset.mem_filter.mpr ⟨f.property,decide_eq_true (by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl|h
        · exact hx
        · exact (Finset.mem_singleton.mp h) ▸ hy)⟩
    have use : some f.val∈sideSet M.faces e.val := by
      have mem : some f.val∈(onEdge M.faces e.val).image some := Finset.mem_image_of_mem _ hit
      dsimp only [sideSet]
      split
      · exact Finset.mem_insert_of_mem mem
      · exact mem
    have p := picked (sides_two M (Finset.card_pos.mpr ⟨_,hit⟩) (atMost e)) use
    have eq : restrictFace M (some f.val)=some f := by simp [restrictFace,f.property]
    exact ⟨e,p.imp (fun h => eq.symm.trans (congrArg (restrictFace M) h)) (fun h => eq.symm.trans (congrArg (restrictFace M) h))⟩

theorem physical_fill (seed : Vertex M) (boundary : ∃ e : Edge M,(onEdge M.faces e.val).card=1)
    (atMost : ∀ e : Edge M,(onEdge M.faces e.val).card≤2)
    (stars : ∀ v,∃ x ls,((data M).star v).Perm ls ∧ Flanks (edgeSides M.faces) x (ls.map Subtype.val) x)
    {v es} (walk : Trail (data M) v es v) : ∃ c,jump (physicalSides M) c=mark es := by
  refine mesh_fill M seed _ ?_ (every_face M boundary atMost) walk
  intro v; obtain ⟨x,ls,order,circuit⟩ := stars v
  exact ⟨_,ls,order,lift_flanks M circuit⟩

end MostLikelyDelaunay.GridDiskMeshGraph
