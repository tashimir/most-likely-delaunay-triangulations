-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.DiskUnionInterior
import MostLikelyDelaunay.CompletionBoxes

namespace MostLikelyDelaunay.FreeFaceOpen

open IncirclePolynomial CompletionBoxes DiskUnionInterior

def closedBox (b : Box) : Set Point := {p |
  |p.1-(b.centre.1:ℝ)| ≤ (b.radius:ℝ) ∧ |p.2-(b.centre.2:ℝ)| ≤ (b.radius:ℝ)}

theorem candidate_mem {b : Box} {p : GridCurves.Point} (hp : b.contains p) :
    GridCurves.realPoint p ∈ closedBox b := by
  obtain ⟨hx,hy⟩ := hp
  change |(p.1:ℝ)-(b.centre.1:ℝ)| ≤ (b.radius:ℝ) ∧ |(p.2:ℝ)-(b.centre.2:ℝ)| ≤ (b.radius:ℝ)
  exact ⟨by exact_mod_cast hx.le,by exact_mod_cast hy.le⟩

theorem rational_box {U : Set Point} (hu : IsOpen U) (existsPoint : U.Nonempty) :
    ∃ b : Box, 0 < b.radius ∧ closedBox b ⊆ U := by
  obtain ⟨p,mem⟩ := existsPoint
  obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp hu p mem
  obtain ⟨a,ha₁,ha₂⟩ := exists_rat_btwn (by linarith only [pos] : p.1-ε/4 < p.1+ε/4)
  obtain ⟨b,hb₁,hb₂⟩ := exists_rat_btwn (by linarith only [pos] : p.2-ε/4 < p.2+ε/4)
  obtain ⟨δ,hδ,hδ'⟩ := exists_rat_btwn (by linarith only [pos] : (0:ℝ) < ε/4)
  refine ⟨⟨(a,b),δ⟩,by exact_mod_cast hδ,?_⟩
  rintro x ⟨hx,hy⟩
  change |x.1-(a:ℝ)| ≤ (δ:ℝ) at hx
  change |x.2-(b:ℝ)| ≤ (δ:ℝ) at hy
  obtain ⟨xl,xu⟩ := abs_le.mp hx
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  apply ball
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem free_box (S : Finset Point) (sep : Separated S) {U : Set Point}
    (hu : IsOpen U) (con : IsConnected U) (esc : ∀ c∈S, ¬ U ⊆ closedDisk c) :
    ∃ b : Box, 0 < b.radius ∧ closedBox b ⊆ U \ unionDisks S := by
  obtain ⟨p,face,clear⟩ := exists_free S sep hu con esc
  exact rational_box (hu.sdiff (closed_union S)) ⟨p,face,clear⟩

theorem free_insertion (S : Finset Point) (sep : Separated S) {U : Set Point}
    (hu : IsOpen U) (con : IsConnected U) (esc : ∀ c∈S, ¬ U ⊆ closedDisk c) :
    ∃ b : Box, 0 < b.radius ∧ ∀ x, b.contains x →
      GridCurves.realPoint x ∈ U ∧ ∀ c∈S, GridCurves.realPoint x ∉ closedDisk c := by
  obtain ⟨b,pos,safe⟩ := free_box S sep hu con esc
  refine ⟨b,pos,fun x hx => ?_⟩
  obtain ⟨inU,out⟩ := safe (candidate_mem hx)
  exact ⟨inU,fun c hc hit => out (mem_union.mpr ⟨c,hc,hit⟩)⟩

end MostLikelyDelaunay.FreeFaceOpen
