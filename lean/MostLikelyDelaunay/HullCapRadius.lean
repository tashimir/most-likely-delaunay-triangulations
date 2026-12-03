-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTuningScales

namespace MostLikelyDelaunay.HullCapRadius
open Set IncirclePolynomial HullCapIntegral HullCapMass
open HullTuningTriangle HullTuningDensity

private theorem edge_coord {x L e : ℝ} {U : ℕ} (hx : |x|≤U) (hL : |L|≤U)
    (he : |e|≤1) : |x-L/2*e|≤2*U+3 ∧ |x+L/2*e|≤2*U+3 := by
  have b := mul_le_mul_of_nonneg_left he (abs_nonneg (L/2))
  rw [←abs_mul, mul_one, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  exact ⟨(abs_sub _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩

private theorem tip_coord {x s h v n t : ℝ} {U : ℕ} (hx : |x|≤U)
    (hs : |s|≤1) (hh : |h|≤2) (hv : |v|≤1) (hn : |n|≤1) (ht : |t|≤1) :
    |x+s*(h*n+v*t)|≤2*U+3 := by
  have a : |h*n|≤2 := by rw [abs_mul];exact (mul_le_mul hh hn (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have b : |v*t|≤1 := by rw [abs_mul];exact (mul_le_mul hv ht (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have ab : |h*n+v*t|≤3 := (abs_add_le _ _).trans (by linarith)
  have c : |s*(h*n+v*t)|≤3 := by rw [abs_mul];exact (mul_le_mul hs ab (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  exact (abs_add_le _ _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) U])

theorem in_disk (F : Frame) {U : ℕ} (bounds : Bounds F U) (shift : |F.shift|≤1/4)
    {s : ℝ} (hs : |s|≤1) : ∀ z∈goodDraw, ∀ p∈tri F s (z.1+F.shift) z.2,
        p.1^2+p.2^2≤((3*U+5:ℕ):ℝ)^2 := by
  intro z hz
  let W : ℝ := 2*U+3
  let box := Icc (-W) W ×ˢ Icc (-W) W
  have toBox (p : Point) (x : |p.1|≤W) (y : |p.2|≤W) : p∈box := ⟨abs_le.mp x,abs_le.mp y⟩
  have h : |z.1+F.shift| ≤ 2 := by
    exact (abs_add_le _ _).trans (by linarith [show |z.1|≤3/2 from abs_le.mpr ⟨by linarith [hz.1.1],hz.1.2⟩])
  have v : |z.2|≤1 := abs_le.mpr hz.2
  have x:=edge_coord bounds.offX bounds.length bounds.tanX
  have y:=edge_coord bounds.offY bounds.length bounds.tanY
  have verts : ({left (scaled F s), right (scaled F s), tip (scaled F s) (z.1+F.shift) z.2}:Set Point)⊆box :=by
    intro p hp
    rcases hp with (rfl | rfl | hp)
    · exact toBox _ x.1 y.1
    · exact toBox _ x.2 y.2
    · have eq : p=tip (scaled F s) (z.1+F.shift) z.2 := hp
      subst p
      exact toBox _ (tip_coord bounds.offX hs h v bounds.normX bounds.tanX)
        (tip_coord bounds.offY hs h v bounds.normY bounds.tanY)
  have incl := convexHull_min verts ((convex_Icc (-W) W).prod (convex_Icc (-W) W) : Convex ℝ box)
  intro p hp
  obtain ⟨px,py⟩:=incl hp
  have xx : p.1^2≤W^2 :=by nlinarith only [mul_nonneg (sub_nonneg.mpr px.2) (sub_nonneg.mpr px.1)]
  have yy : p.2^2≤W^2 :=by nlinarith only [mul_nonneg (sub_nonneg.mpr py.2) (sub_nonneg.mpr py.1)]
  push_cast
  dsimp [W] at xx yy
  nlinarith [sq_nonneg (U:ℝ),Nat.cast_nonneg (α:=ℝ) U]

end MostLikelyDelaunay.HullCapRadius
