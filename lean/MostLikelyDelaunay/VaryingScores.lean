-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.VaryingRecords

namespace MostLikelyDelaunay.VaryingScores
open CellRealization GeometryLabels GeometryRays GeometryFields VaryingRecords
open VaryingNearTie VaryingMarks GridCurves
open scoped InnerProductSpace

theorem field_appears {I J : Type*} [DecidableEq J] (items : List J) (cell : J→Cell)
    (θ : J→ℚ) (labels : J→Fin 4→I) (p : I→Point) (nd : Function.Injective p)
    (reads : ∀ j i,p (labels j i)=site (cell j) i)
    (privateD : ∀ q r i,labels q i=labels r 3 → q=r ∧ i=3) (j : J) (w : I→ℂ) :
    score (cell j) (fun i=>complexOf (shift (marks items cell θ) (p (labels j i)))) (w ∘ labels j)
    = score (cell j) (fun _=>0) (w ∘ labels j) + if j∈items then (θ j:ℝ) else 0 :=by
  have zero : complexOf 0=(0:ℂ):=by apply Complex.ext <;> norm_num [complexOf]
  have mul (f : ℚ) : complexOf (f • rayQ (cell j) 3)=(f:ℝ) • ray (cell j) 3 :=by
    apply Complex.ext <;> simp [complexOf,rayQ,ray,smul_eq_mul]
  have self : inner ℝ (ray (cell j) 3) (ray (cell j) 3)=1 :=by
    rw [real_inner_self_eq_norm_sq,ray_unit];norm_num
  dsimp only [score,stages,DecisionReadout.value]
  simp_rw [correct items cell θ labels p nd reads privateD]
  by_cases h:j∈items
  · simp only [h,true_and,show (0:Fin 4)≠3 by decide,show (1:Fin 4)≠3 by decide,
      show (2:Fin 4)≠3 by decide,ite_false,ite_true,zero,add_zero,mul,
      inner_add_right,real_inner_smul_right,self,mul_one,Rat.cast_neg]
    ring
  · simp [h,zero]

end MostLikelyDelaunay.VaryingScores
