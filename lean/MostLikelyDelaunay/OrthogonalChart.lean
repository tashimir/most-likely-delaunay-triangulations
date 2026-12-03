-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.OrthogonalVisibility
import MostLikelyDelaunay.RouteGeometry

namespace MostLikelyDelaunay.OrthogonalVisibility

def bar {n m : ℕ} (D : Bars n m) (v : Fin n) : RouteGeometry.Bar :=
  ⟨left D v,right D v,level D v⟩

def corridor {n m : ℕ} (D : Bars n m) (e : Fin m) : RouteGeometry.Corridor :=
  ⟨column D e,level D (D.low e),level D (D.high e)⟩

theorem chart {n m : ℕ} (D : Bars n m) (ok : Clear D) :
    RouteGeometry.Chart (List.ofFn (bar D)) (List.ofFn (corridor D)) := by
  constructor
  · intro b hb c hc ne
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hc
    have diff : u≠v := fun h => ne (h ▸ rfl)
    simp only [RouteGeometry.Gap, bar]
    exact_mod_cast level_gap D diff
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    simp only [corridor]
    exact_mod_cast level_before D (ok.upwards i)
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact ⟨⟨_,List.mem_ofFn.mpr ⟨D.low i,rfl⟩,rfl⟩,_,List.mem_ofFn.mpr ⟨D.high i,rfl⟩,rfl⟩
  · intro e he f hf ne
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    have diff : i≠j := fun h => ne (h ▸ rfl)
    simp only [RouteGeometry.Gap, corridor]
    exact_mod_cast column_gap D diff
  · intro b hb e he lo hi
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    simp only [bar, corridor] at lo hi ⊢
    exact_mod_cast clearance D ok i v (by exact_mod_cast lo) (by exact_mod_cast hi)

theorem endpoints {n m : ℕ} (D : Bars n m) (ok : Clear D) (e : Fin m)
    (v : Fin n) (atEnd : v = D.low e ∨ v = D.high e) :
    (bar D v).left+100 ≤ (corridor D e).x ∧ (corridor D e).x+100 ≤ (bar D v).right := by
  have hit : D.left v ≤ D.column e ∧ D.column e ≤ D.right v := by
    rcases atEnd with rfl|rfl
    · exact ok.lowerHits e
    · exact ok.upperHits e
  simp only [bar, corridor]
  exact_mod_cast hits D e v hit

end MostLikelyDelaunay.OrthogonalVisibility
