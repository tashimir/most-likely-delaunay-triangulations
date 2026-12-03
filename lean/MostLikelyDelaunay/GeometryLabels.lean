-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GridRawContactGeometry
import MostLikelyDelaunay.CellObservation

namespace MostLikelyDelaunay.GeometryLabels
open GridCurves CellRealization VoronoiSegment GridSparsePipeline

abbrev Label (xs : List Point) := Fin xs.length

def site (c : Cell) (i : Fin 4) : Point := (vertices c)[i.val]'(by
  simp [vertices,localSites])

theorem sites (c : Cell) : List.ofFn (site c) = vertices c := by
  apply List.ext_getElem <;> simp [site,vertices,localSites]

structure Chart (xs : List Point) (c : Cell) where
  vertex : Fin 4 → Label xs
  reads : ∀ i,xs.get (vertex i)=site c i
  distinct : Function.Injective vertex
  exterior : ∀ j : Label xs, (∀ i,vertex i≠j) → 1<sq (xs.get j) (centre c.pos)

def closedSites (xs : List Point) (c : Cell) := xs.toFinset.filter (fun p => sq p (centre c.pos)≤1)

theorem listOf {xs : List Point} {c : Cell} (nd : xs.Nodup)
    (par : 0<c.t ∧ c.t<1/4) (all : closedSites xs c=(vertices c).toFinset) :
    Nonempty (Chart xs c) := by
  have mem (i : Fin 4) : site c i∈vertices c := List.getElem_mem ..
  have existsIndex (i : Fin 4) : site c i∈xs := by
    have h:=List.mem_toFinset.mpr (mem i)
    rw [←all] at h
    exact List.mem_toFinset.mp (Finset.mem_filter.mp h).1
  let v (i : Fin 4) : Label xs := ⟨xs.idxOf (site c i),List.idxOf_lt_length_of_mem (existsIndex i)⟩
  have read (i : Fin 4) : xs.get (v i)=site c i := xs.getElem_idxOf ..
  have inj : Function.Injective (site c) := by
    have lc : (List.ofFn (site c)).toFinset.card=(List.ofFn (site c)).length := by
      rw [sites,vertices_four c par.1 par.2]; simp [vertices,localSites]
    apply List.nodup_ofFn.mp
    exact List.nodup_iff_length_dedup_eq.mpr lc
  refine ⟨v,read,fun a b h => inj ((read a).symm.trans ((congrArg xs.get h).trans (read b))),?_⟩
  intro j miss
  by_contra! le
  have ins : xs.get j∈closedSites xs c := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (xs.get_mem _),le⟩
  rw [all,←sites,List.mem_toFinset,List.mem_ofFn] at ins
  obtain ⟨i,h⟩:=ins
  exact miss i ((List.Nodup.get_inj_iff nd).mp ((read i).trans h))

theorem actual {raw : List GridEdgeListProducer.Arc} {r : Result} {t u : ℚ}
    (ht : 0<t ∧ t<1/4) (hu : 0<u ∧ u<1/4) (cert : Certified raw r)
    (realizes : GridRawContactGeometry.Realizes raw t u r) :
    ∃ D : OrthogonalVisibility.Bars (GridSparseLabels.names raw).length (GridSparseLabels.encoded raw).length,
      RoutingInput.Represents D (GridSparseLabels.encoded raw).get ∧
      (∀ c∈records D t u, Nonempty (Chart r.completion c)) ∧
      r.cells=centres (records D t u) := by
  obtain ⟨D,rep,_,axes,locs⟩:=realizes
  rw [←GridCellContactModel.centres_exact] at locs
  obtain ⟨_,_,_,_,_,_,_,ready,spec,last,_⟩:=cert
  have eq (c : Cell) (hc : c∈records D t u) : closedSites r.completion c=(vertices c).toFinset := by
    have cen : centre c.pos∈r.cells.toFinset := List.mem_toFinset.mpr (locs ▸ List.mem_map.mpr ⟨c,hc,rfl⟩)
    have keep:=spec.2.2.2.2.2.1 _ cen
    have four:=ready.2.2.2 _ cen
    have pars:=canonical_parameters D ht hu c hc
    have sub : (vertices c).toFinset⊆r.sites.toFinset.filter (fun x => sq x (centre c.pos)=1) := by
      intro x hx
      have mem:= List.mem_toFinset.mp hx
      refine Finset.mem_filter.mpr ⟨?_,vertices_unit c mem⟩
      rw [axes]; exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c,hc,mem⟩)
    have equal := Finset.eq_of_subset_of_card_le sub (by rw [four,vertices_four _ pars.1 pars.2])
    unfold closedSites
    rw [last,keep,equal]
  refine ⟨D,rep,fun c hc => listOf (last ▸ spec.1) (canonical_parameters D ht hu c hc) (eq c hc),locs⟩

end MostLikelyDelaunay.GeometryLabels
