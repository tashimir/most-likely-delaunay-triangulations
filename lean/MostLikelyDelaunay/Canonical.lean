-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CandidateTemplate

namespace MostLikelyDelaunay.Canonical
open GridSparseLabels GridEdgeListProducer SingleConstruction CandidateTemplate PlaneLayoutGrid PlaneLayoutDrawing
open BitGridInputEmbedding CellRealization GridSparsePipeline GridSparseTableBits

theorem succeeds {raw : List Arc} (deg : Degree raw) (simple : Simple raw) (planar : Planar raw) :
    (compute (encoded raw)).isSome := by
  obtain ⟨_,_,work⟩:=GridSparseEndToEnd.contact_layout_and_completion
  have q : 0<(1/8:ℚ) ∧ (1/8:ℚ)<1/4 := by norm_num
  obtain ⟨_,_,⟨out,done,_⟩,_⟩:=work raw q q deg simple planar
  simp [done]

def template (raw : List Arc) (deg : Degree raw) (simple : Simple raw) (planar : Planar raw) : Template raw := by
  let out:=(compute (encoded raw)).get (succeeds deg simple planar)
  have done : compute (encoded raw)=some out := (Option.some_get _).symm
  let D:=bars (drawing out.grid)
  have q : 0<(1/8:ℚ) ∧ (1/8:ℚ)<1/4 := by norm_num
  have data : ∀ {t u : ℚ},(0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
      RoutingInput.Represents D (encoded raw).get ∧ GridCellContactModel.Contacts D ∧
      baseSites raw t u=allSites (records D t u) ∧
      baseCentres raw t u=(VisibilityOutline.centres D).map centre ∧
      DrawingToCells.CompletionInput (baseSites raw t u) (baseCentres raw t u) := by
    intro t u ht hu
    obtain ⟨_,_,work⟩:=GridSparseEndToEnd.contact_layout_and_completion
    obtain ⟨r,run,⟨_,_,_,_,_,_,_,ready,_⟩,_⟩:=work raw ht hu deg simple planar
    have h:=same_layout done deg simple planar run
    exact ⟨h.1,h.2.1,
      by simpa only [baseSites,run,Option.map_some,Option.getD_some] using h.2.2.1,
      by simpa only [baseCentres,run,Option.map_some,Option.getD_some] using h.2.2.2,
      by simpa only [baseSites,baseCentres,run,Option.map_some,Option.getD_some] using ready⟩
  have size : (VisibilityOutline.centres D).length≤96643*((names raw).length+1)^3 := by
    obtain ⟨_,_,W⟩:=GridRawContactGeometry.contact_layout
    obtain ⟨r,eq,_,_,bound,_⟩:=W raw q q deg simple planar
    have cnt:=congrArg List.length (data q q).2.2.2.1
    simp only [baseCentres,eq,Option.map_some,Option.getD_some,List.length_map] at cnt
    exact cnt ▸ bound
  exact ⟨D,(data q q).1,(data q q).2.1,size,fun ht hu=>(data ht hu).2.2⟩

end MostLikelyDelaunay.Canonical
