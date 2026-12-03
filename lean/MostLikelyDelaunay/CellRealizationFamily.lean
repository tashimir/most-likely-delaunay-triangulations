-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.CellRealizationShape
import MostLikelyDelaunay.CompletionTheorem

namespace MostLikelyDelaunay.CellRealization

open GridCurves VoronoiSegment

def allSites (cells : List Cell) := cells.flatMap vertices
def centres (cells : List Cell) := cells.map fun c => centre c.pos

def Routed (cells : List Cell) : Prop :=
  (∀ c∈cells, ∀ b∈cells, c.pos=b.pos → c=b) ∧
  (∀ c∈cells, ∀ b∈cells, ∀ d : Dir, b.pos=next c.pos d → d∈ports c)

def Parameters (cells : List Cell) : Prop := ∀ c∈cells, 0<c.t ∧ c.t<1/4

theorem centres_sep (cells : List Cell) {p q : Point} (hp : p∈(centres cells).toFinset)
    (hq : q∈(centres cells).toFinset) (ne : p≠q) : 4≤sq p q := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact separated (fun h => ne (congrArg centre h))

theorem discs_empty (cells : List Cell) {p x : Point} (hp : p∈(centres cells).toFinset)
    (hx : x∈(allSites cells).toFinset) : 1≤sq x p := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
  by_cases same : a.pos=b.pos
  · rw [same, vertices_unit b hb]
  · exact exterior same (vertices_unit b hb)

theorem sites_covered (cells : List Cell) {x : Point} (hx : x∈(allSites cells).toFinset) :
    ∃ p∈(centres cells).toFinset, sq x p=1 := by
  obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
  exact ⟨centre b.pos,List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩),vertices_unit b hs⟩

theorem boundary_sites {cells : List Cell} (routes : Routed cells) {c : Cell} (hc : c∈cells) :
    (allSites cells).toFinset.filter (fun x => sq x (centre c.pos)=1) = (vertices c).toFinset := by
  ext x
  simp only [Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨hx,eq⟩
    obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp hx
    by_cases same : c.pos=b.pos
    · rwa [routes.1 c hc b hb same]
    · obtain ⟨d,near,whereAt,_⟩ := contact same (vertices_unit b hs) eq.le
      rw [whereAt]
      exact port_mem c (routes.2 c hc b hb d near)
  · intro h
    exact ⟨List.mem_flatMap.mpr ⟨c,hc,h⟩,vertices_unit c h⟩

theorem four_on_each {cells : List Cell} (routes : Routed cells) (pars : Parameters cells)
    {p : Point} (hp : p∈(centres cells).toFinset) :
    ((allSites cells).toFinset.filter (fun x => sq x p=1)).card=4 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  rw [boundary_sites routes ha]
  exact vertices_four a (pars a ha).1 (pars a ha).2

theorem complete_from_cells : ∃ C k : ℕ, ∀ cells : List Cell, Routed cells → Parameters cells →
    CompletionTheorem.Specification (allSites cells) (centres cells) ∧
    CompletionTheorem.bitTime (allSites cells) (centres cells) ≤
      C*(CompletionBudget.inputBits (allSites cells) (centres cells)+1)^k := by
  obtain ⟨C,k,ok⟩ := CompletionTheorem.cell_completion_cost
  refine ⟨C,k,fun cells routes params => ?_⟩
  rw [← CompletionBudget.input_length]
  exact ok _ _ (fun _ ha _ hb ne => centres_sep cells ha hb ne)
    (fun _ hc _ hx => discs_empty cells hc hx) (fun _ hx => sites_covered cells hx)
    (fun _ hc => four_on_each routes params hc)

end MostLikelyDelaunay.CellRealization
