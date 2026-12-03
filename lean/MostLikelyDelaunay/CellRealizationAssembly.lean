-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellRealizationFrames
import MostLikelyDelaunay.RouteGeometry
import Mathlib.Data.Finset.Card

namespace MostLikelyDelaunay.CellRealization

open RouteGeometry

def neighborDirs (zs : List Grid) (z : Grid) : Finset Dir :=
  (dirs.filter fun d => decide (next z d∈zs)).toFinset

theorem neighbor_degree (zs : List Grid) (z : Grid) : (neighborDirs zs z).card = degree zs z :=
  List.toFinset_card_of_nodup ((by decide : dirs.Nodup).filter _)

@[simp] theorem mem_neighborDirs {zs : List Grid} {z : Grid} {d : Dir} :
    d∈neighborDirs zs z ↔ next z d∈zs := by
  have hd : d∈dirs := by cases d <;> decide
  simp [neighborDirs,hd]

theorem direction_inj (z : Grid) : Function.Injective (next z) := by
  intro a b h
  cases a <;> cases b <;> simp_all [next,Prod.ext_iff] <;> omega

theorem next_adjacent (z : Grid) (d : Dir) : adjacent z (next z d) := by
  cases d <;> simp [adjacent,next]

theorem reverse_adjacent {p q : Grid} (h : adjacent p q) : adjacent q p := by
  unfold adjacent at *; omega

theorem unique_near_bridge {bs es} (C : Chart bs es) {p : Grid} {e f : Corridor}
    (he : e∈es) (hf : f∈es) (a : adjacent p (bridge e)) (b : adjacent p (bridge f)) : e=f := by
  by_contra h
  have gap := C.columns e he f hf h
  have a' := adjacent_close a
  have b' := adjacent_close b
  simp only [close,bridge] at a' b'
  unfold Gap at gap; omega

private theorem bridge_directions {d : Dir} {e : Corridor} {s : Side}
    (h : next (bridge e) d = tip e s) : d=.north ∨ d=.south := by
  cases d <;> cases s <;> simp_all [next,bridge,tip,Prod.ext_iff]

theorem assembly_degree {ι : Type} {bs es} (C : Chart bs es)
    (barOf : ι → Bar) (cycle : ι → List Grid) (zs : List Grid)
    (bars_mem : ∀ i, barOf i∈bs) (levels : Function.Injective (fun i => (barOf i).level))
    (supported : ∀ i, ∀ z∈cycle i, solid es (barOf i) z)
    (local_degree : ∀ i, ∀ z∈cycle i, degree (cycle i) z≤2)
    (members : ∀ z, z∈zs ↔ (∃ i, z∈cycle i) ∨ ∃ e∈es, z=bridge e) :
    ∀ z∈zs, degree zs z≤3 := by
  intro z hz
  rw [← neighbor_degree]
  rcases (members z).mp hz with ⟨i,hi⟩|⟨e,he,rfl⟩
  · have cycle_neighbour (j : ι) (d : Dir) (hj : next z d∈cycle j) : next z d∈cycle i := by
      by_cases h : i=j
      · rwa [h]
      · exact False.elim (vertex_separation C (bars_mem i) (bars_mem j) (fun eq => h (levels eq))
          (supported i z hi) (supported j _ hj) (adjacent_close (next_adjacent z d)))
    obtain ⟨bound,found⟩ :
        ∃ d₀ : Dir, ∀ d, d∈neighborDirs zs z → d∈neighborDirs (cycle i) z ∨ d=d₀ := by
      by_cases near : ∃ d : Dir, ∃ e∈es, next z d=bridge e
      · obtain ⟨anchor,f,hf,h'⟩ := near
        refine ⟨anchor,?_⟩
        intro d hd
        rcases (members _).mp (mem_neighborDirs.mp hd) with ⟨j,hj⟩|⟨e,he,h⟩
        · exact Or.inl (mem_neighborDirs.mpr (cycle_neighbour j d hj))
        · have same := unique_near_bridge C he hf (h ▸ next_adjacent z d) (h' ▸ next_adjacent z anchor)
          exact Or.inr (direction_inj z (h.trans ((congrArg bridge same).trans h'.symm)))
      · refine ⟨.east,?_⟩
        intro d hd
        rcases (members _).mp (mem_neighborDirs.mp hd) with ⟨j,hj⟩|⟨e,he,h⟩
        · exact Or.inl (mem_neighborDirs.mpr (cycle_neighbour j d hj))
        · exact False.elim (near ⟨d,e,he,h⟩)
    have subset : neighborDirs zs z ⊆ insert bound (neighborDirs (cycle i) z) := by
      intro d hd
      rcases found d hd with hin|eq
      · exact Finset.mem_insert_of_mem hin
      · exact eq ▸ Finset.mem_insert_self _ _
    have card := (Finset.card_le_card subset).trans (Finset.card_insert_le ..)
    simp only [neighbor_degree] at card ⊢
    have localBound := local_degree i z hi
    omega
  · have subset : neighborDirs zs (bridge e) ⊆ ({Dir.north,Dir.south} : Finset Dir) := by
      intro d hd
      rcases (members _).mp (mem_neighborDirs.mp hd) with ⟨j,hj⟩|⟨f,hf,h⟩
      · obtain ⟨s,_,eq⟩ := (bridge_neighbours C he (bars_mem j)).mp
          ⟨supported j _ hj,next_adjacent _ d⟩
        have choices := bridge_directions eq
        simpa using choices
      · by_cases same : e=f
        · subst f
          have a := h ▸ next_adjacent (bridge e) d
          simp [adjacent] at a
        · exact False.elim (bridges_apart C he hf same (adjacent_close (h ▸ next_adjacent _ d)))
    exact (Finset.card_le_card subset).trans (by decide)

theorem complete_assembly {ι : Type} {bs es} (C : Chart bs es)
    (barOf : ι → Bar) (cycle : ι → List Grid) (zs : List Grid)
    (bars_mem : ∀ i, barOf i∈bs) (levels : Function.Injective (fun i => (barOf i).level))
    (supported : ∀ i, ∀ z∈cycle i, solid es (barOf i) z)
    (local_degree : ∀ i, ∀ z∈cycle i, degree (cycle i) z≤2)
    (members : ∀ z, z∈zs ↔ (∃ i, z∈cycle i) ∨ ∃ e∈es, z=bridge e)
    (param : Grid → ℚ) (range : ∀ z∈zs, 0<param z ∧ param z<1/4) :
    let cells := zs.map (defaultCell zs param)
    CompletionTheorem.Specification (allSites cells) (centres cells) :=
  complete_degree_three zs param (assembly_degree C barOf cycle zs bars_mem levels supported local_degree members) range

end MostLikelyDelaunay.CellRealization
