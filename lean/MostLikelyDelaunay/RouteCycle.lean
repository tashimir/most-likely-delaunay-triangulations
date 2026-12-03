-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.RouteArrows
import Mathlib.Data.List.Chain

namespace MostLikelyDelaunay.RouteCycle

open BarOutline RouteWalk RouteBoundary RouteInduced RouteOrder RouteGeometry

private theorem progression (f : ℕ → Grid) (n : ℕ) (R : Grid → Grid → Prop)
    (h : ∀ i<n, R (f i) (f (i+1))) :
    (∃ tail, (List.range (n+1)).map f = f 0::tail) ∧ ((List.range (n+1)).map f).IsChain R := by
  constructor
  · rw [List.range_succ_eq_map,List.map_cons]; exact ⟨_,rfl⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map,List.length_range] at hi
    simpa only [List.getElem_map,List.getElem_range] using h i (by omega)

private theorem axis_full (a b : ℤ) :
    axis a b ++ [b] = (List.range ((b-a).natAbs+1)).map
      (fun i : ℕ => if a≤b then a+(i:ℤ) else a-(i:ℤ)) := by
  rw [List.range_succ,List.map_append]
  unfold axis
  congr 1
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
  split <;> omega

theorem stroke_path {a b : Grid} (ax : Aligned a b) (R : Grid → Grid → Prop)
    (localStep : ∀ p∈stroke a b, R p (move a b p)) :
    (∃ tail,stroke a b ++ [b]=a::tail) ∧ (stroke a b ++ [b]).IsChain R := by
  obtain ⟨x,y⟩ := a; obtain ⟨u,v⟩ := b
  by_cases hx : x=u
  · subst u
    let f := fun i : ℕ => (x,if y≤v then y+(i:ℤ) else y-(i:ℤ))
    have chart : stroke (x,y) (x,v) ++ [(x,v)] = (List.range ((v-y).natAbs+1)).map f := by
      simp only [stroke,↓reduceIte]
      rw [← List.map_singleton (f:=fun z => (x,z)) (a:=v),← List.map_append,axis_full,List.map_map]; rfl
    rw [chart]
    have z := progression f (v-y).natAbs R (by
      intro i hi
      have hit : f i ∈ stroke (x,y) (x,v) := by
        rw [vertical]; dsimp [f]; split <;> omega
      have step := localStep (f i) hit
      convert step using 1
      dsimp [f,move]; split <;> simp <;> omega)
    simpa [f] using z
  · have hy : y=v := ax.resolve_left hx
    subst v
    let f := fun i : ℕ => (if x≤u then x+(i:ℤ) else x-(i:ℤ),y)
    have chart : stroke (x,y) (u,y) ++ [(u,y)] = (List.range ((u-x).natAbs+1)).map f := by
      simp only [stroke,hx,↓reduceIte]
      rw [← List.map_singleton (f:=fun z => (z,y)) (a:=u),← List.map_append,axis_full,List.map_map]; rfl
    rw [chart]
    have z := progression f (u-x).natAbs R (by
      intro i hi
      have hit : f i ∈ stroke (x,y) (u,y) := by
        rw [horizontal]; dsimp [f]; split <;> omega
      have step := localStep (f i) hit
      convert step using 1
      dsimp [f,move]; simp only [hx,↓reduceIte]; split <;> simp <;> omega)
    simpa [f] using z

theorem whole_path {a xs} (ax : path Aligned a xs) (R : Grid → Grid → Prop)
    (localStep : ∀ xy∈nodes a xs, ∀ p∈stroke xy.1 xy.2, R p (move xy.1 xy.2 p)) :
    (∃ tail,walk a xs ++ [finish a xs]=a::tail) ∧ (walk a xs ++ [finish a xs]).IsChain R := by
  induction xs generalizing a with
  | nil => exact ⟨⟨[],rfl⟩,.singleton _⟩
  | cons b bs ih =>
    obtain ⟨⟨head,hhead⟩,h1⟩ := stroke_path ax.1 R (localStep _ (.head _))
    obtain ⟨⟨tail,ht⟩,h2⟩ := ih ax.2 (fun xy h => localStep xy (.tail _ h))
    simp only [walk,finish,List.append_assoc,ht]
    rw [ht] at h2
    constructor
    · refine ⟨head++tail,?_⟩
      simpa only [List.cons_append,List.nil_append,List.append_assoc] using congrArg (· ++ tail) hhead
    · simpa only [List.cons_append,List.nil_append,List.append_assoc] using
        h1.append_overlap (l₃:=tail) h2 (by simp)

theorem ordered (b : BarOutline.Bar) :
    (boundary b ++ [start b]).IsChain (forward (start b) (targets b)) := by
  rw [as_walk]
  simpa only [closed b] using (whole_path (aligned b) (forward (start b) (targets b))
    (fun xy hxy p hp => ⟨xy,hxy,hp,rfl⟩)).2

end MostLikelyDelaunay.RouteCycle
