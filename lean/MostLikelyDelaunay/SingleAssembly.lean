-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.Separate

namespace MostLikelyDelaunay.SingleAssembly
open GridCurves VoronoiSegment Separate

theorem circles {ps cs : Family k} (i : Fin k) {v : Point} (hv : v∈cs i) :
    let r := radius ps cs
    ((records r ps).toFinset.filter (fun x => sq x (shift r i v)=1)) =
      ((ps i).toFinset.filter (fun x => sq x v=1)).image (shift r i) := by
  classical
  dsimp only
  ext x
  simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_image]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨j,y,hy,rfl⟩ := mem_records.mp hx
    by_cases e : j=i
    · subst j
      exact ⟨y,⟨hy,(isometry ..).symm.trans h⟩,rfl⟩
    · have sep := separated e (fits (ps:=ps) (cs:=cs) (.inl hy)) (fits (.inr hv))
      linarith
  · rintro ⟨y,⟨hy,h⟩,rfl⟩
    exact ⟨mem_records.mpr ⟨i,y,hy,rfl⟩,(isometry ..).trans h⟩

theorem ready {ps cs : Family k} (h : ∀ i, DrawingToCells.CompletionInput (ps i) (cs i)) :
    let r := radius ps cs
    DrawingToCells.CompletionInput (records r ps) (records r cs) := by
  classical
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu v hv ne
    obtain ⟨i,a,ha,rfl⟩ := mem_records.mp (List.mem_toFinset.mp hu)
    obtain ⟨j,b,hb,rfl⟩ := mem_records.mp (List.mem_toFinset.mp hv)
    by_cases eq : i=j
    · subst j
      rw [isometry]
      exact (h i).1 a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb) (fun g => ne (congrArg _ g))
    · exact (by norm_num : (4:ℚ)≤16).trans (separated eq (fits (.inr ha)) (fits (.inr hb)))
  · intro c hc x hx
    obtain ⟨i,a,ha,rfl⟩ := mem_records.mp (List.mem_toFinset.mp hc)
    obtain ⟨j,b,hb,rfl⟩ := mem_records.mp (List.mem_toFinset.mp hx)
    by_cases eq : j=i
    · subst j
      rw [isometry]
      exact (h i).2.1 _ (List.mem_toFinset.mpr ha) _ (List.mem_toFinset.mpr hb)
    · exact (by norm_num : (1:ℚ)≤16).trans (separated eq (fits (.inl hb)) (fits (.inr ha)))
  · intro x hx
    obtain ⟨i,a,ha,rfl⟩ := mem_records.mp (List.mem_toFinset.mp hx)
    obtain ⟨c,hc,one⟩ := (h i).2.2.1 _ (List.mem_toFinset.mpr ha)
    exact ⟨_,List.mem_toFinset.mpr (mem_records.mpr ⟨i,c,List.mem_toFinset.mp hc,rfl⟩),(isometry ..).trans one⟩
  · intro c hc
    obtain ⟨i,a,ha,rfl⟩ := mem_records.mp (List.mem_toFinset.mp hc)
    rw [circles i ha, Finset.card_image_of_injective _ (injective _ _)]
    exact (h i).2.2.2 _ (List.mem_toFinset.mpr ha)

theorem complete : ∃ C d : ℕ, ∀ {k : ℕ} (ps cs : Family k),
    (∀ i, DrawingToCells.CompletionInput (ps i) (cs i)) →
    let r := radius ps cs
    let P := records r ps
    let S := records r cs
    CompletionTheorem.Specification P S ∧
      CompletionTheorem.bitTime P S ≤ C*((CompletionBudget.tape P ++ CompletionBudget.tape S).length+1)^d := by
  obtain ⟨C,d,work⟩ := CompletionTheorem.cell_completion_cost
  refine ⟨C,d,fun ps cs h => ?_⟩
  have ready' := ready h
  exact work _ _ ready'.1 ready'.2.1 ready'.2.2.1 ready'.2.2.2

end MostLikelyDelaunay.SingleAssembly
