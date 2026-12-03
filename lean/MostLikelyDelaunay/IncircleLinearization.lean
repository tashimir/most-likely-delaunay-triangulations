-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.IncirclePolynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace MostLikelyDelaunay.IncircleLinearization

open IncirclePolynomial

noncomputable def lifted (a b c d : Point) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a.1,a.2,normSq a,1; b.1,b.2,normSq b,1; c.1,c.2,normSq c,1; d.1,d.2,normSq d,1]

theorem det_lifted (a b c d : Point) : (lifted a b c d).det = incircle a b c d := by
  rw [Matrix.det_succ_column _ (2 : Fin 4), Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change
    (-1:ℝ)^2*normSq a*(b.1*c.2*1-b.1*1*d.2-b.2*c.1*1+b.2*1*d.1+1*c.1*d.2-1*c.2*d.1) +
    (-1:ℝ)^3*normSq b*(a.1*c.2*1-a.1*1*d.2-a.2*c.1*1+a.2*1*d.1+1*c.1*d.2-1*c.2*d.1) +
    (-1:ℝ)^4*normSq c*(a.1*b.2*1-a.1*1*d.2-a.2*b.1*1+a.2*1*d.1+1*b.1*d.2-1*b.2*d.1) +
    (-1:ℝ)^5*normSq d*(a.1*b.2*1-a.1*1*c.2-a.2*b.1*1+a.2*1*c.1+1*b.1*c.2-1*b.2*c.1) = _
  unfold incircle orient
  ring

noncomputable def displaced (a u : Point) (h : ℝ) : Point :=
  (a.1+h*u.1, a.2+h*u.2)

theorem lifted_difference (a u : Point) (h : ℝ) :
    normSq (displaced a u h)-normSq a = h*(2*dot a u+h*normSq u) := by
  unfold displaced dot normSq
  ring

noncomputable def radial (a b c d u v w z : Point) : ℝ :=
  2*(dot a u*orient b c d - dot b v*orient a c d +
    dot c w*orient a b d - dot d z*orient a b c)

private noncomputable def term (h : ℝ) (a u b c d v w z : Point) : ℝ :=
  (2*dot a u+h*normSq u)*orient (displaced b v h) (displaced c w h) (displaced d z h)

private noncomputable def slope (a b c d u v w z : Point) (h : ℝ) : ℝ :=
  term h a u b c d v w z - term h b v a c d u w z +
  term h c w a b d u v z - term h d z a b c u v w

private theorem path (a b c d u v w z : Point)
    (ha : normSq a=1) (hb : normSq b=1) (hc : normSq c=1) (hd : normSq d=1) (h : ℝ) :
    incircle (displaced a u h) (displaced b v h) (displaced c w h) (displaced d z h) =
      h*slope a b c d u v w z h := by
  rw [shifted _ _ _ _ 1, ← ha, lifted_difference a u, ha, ← hb, lifted_difference b v,
    hb, ← hc, lifted_difference c w, hc, ← hd, lifted_difference d z]
  unfold slope term
  ring

theorem derivative (a b c d u v w z : Point)
    (ha : normSq a=1) (hb : normSq b=1) (hc : normSq c=1) (hd : normSq d=1) :
    HasDerivAt (fun h => incircle (displaced a u h) (displaced b v h) (displaced c w h) (displaced d z h))
      (radial a b c d u v w z) 0 := by
  have hs : DifferentiableAt ℝ (slope a b c d u v w z) 0 := by
    unfold slope term orient displaced
    fun_prop
  simp_rw [path a b c d u v w z ha hb hc hd]
  have hh := (hasDerivAt_id (0:ℝ)).mul hs.hasDerivAt
  change HasDerivAt (fun h => h*slope a b c d u v w z h) _ 0 at hh
  convert hh using 1
  simp [slope,term,displaced,radial]
  ring

theorem tangential_derivative (a b c d u v w z : Point)
    (ha : normSq a=1) (hb : normSq b=1) (hc : normSq c=1) (hd : normSq d=1)
    (hu : dot a u=0) (hv : dot b v=0) (hw : dot c w=0) (hz : dot d z=0) :
    HasDerivAt (fun h => incircle (displaced a u h) (displaced b v h) (displaced c w h) (displaced d z h)) 0 0 := by
  simpa [radial,hu,hv,hw,hz] using derivative a b c d u v w z ha hb hc hd

end MostLikelyDelaunay.IncircleLinearization
