-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankGaussian

namespace MostLikelyDelaunay.RankParabola
open MeasureTheory Fallback TypeClassifier StabilityFaces RankOrbit
open RankIncidence RankGaussian RankTypes IncirclePolynomial

theorem classification (n : ℕ) : classify (sites n)=some (faces n) :=by
  classical
  rw [geometric,ite_eq_left (generic n)]
  rfl

private theorem successive {n : ℕ} (hn:3≤n) {u v : Fin n} (next : v.val=u.val+1) :
    boundary (faces n) u v :=by
  have uv:u≠v:=fun e=>by have :=congrArg Fin.val e;omega
  apply RankBoundary.boundary_of_support (classification n) hn uv
  intro z zu zv
  have neq (a b : Fin n) (h:a≠b) : a.val≠b.val :=fun e=>h (Fin.ext e)
  have uZ:=neq _ _ zu
  have vZ:=neq _ _ zv
  change 0<orient (curve (x u)) (curve (x v)) (curve (x z))
  rw [area_curve]
  have ab:0<x v-x u :=by unfold x; exact sub_pos.mpr (by exact_mod_cast (show u.val+1<v.val+1 by omega))
  by_cases low:z.val<u.val
  · obtain ⟨a,b⟩ : x z-x u<0 ∧ x z-x v<0 :=by
      unfold x
      constructor <;> apply sub_neg.mpr <;> exact_mod_cast (by omega : _)
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ab a) b
  · obtain ⟨a,b⟩ : 0<x z-x u ∧ 0<x z-x v :=by
      unfold x
      constructor <;> apply sub_pos.mpr <;> exact_mod_cast (by omega : _)
    exact mul_pos (mul_pos ab a) b

theorem all_boundary {n : ℕ} (hn:3≤n) (u:Fin n) : ∃ v,boundary (faces n) u v :=by
  by_cases more:u.val+1<n
  · exact ⟨⟨u.val+1,more⟩,successive hn rfl⟩
  · let v:Fin n:=⟨u.val-1,by omega⟩
    have next:u.val=v.val+1 :=by dsimp [v];omega
    obtain ⟨vu,c,facet,unique⟩:=successive hn next
    have flip (t:Fin n) : third (faces n) v u t ↔ third (faces n) u v t :=by
      simp only [third,Finset.insert_comm v u]
    exact ⟨v,vu.symm,c,(flip c).mp facet,fun t h=>unique t ((flip t).mpr h)⟩

theorem rare (n : ℕ) (hn:3≤n) :
    prob (faces n)≤2*16^n/((n.factorial:ℝ)*(n-1).factorial) :=upper_convex hn (all_boundary hn)

end MostLikelyDelaunay.RankParabola
