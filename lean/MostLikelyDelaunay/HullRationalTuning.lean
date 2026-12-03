-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullBisection
import MostLikelyDelaunay.HullTuningScales

namespace MostLikelyDelaunay.HullRationalTuning
open HullExecutable HullEdgePolynomial HullCapIntegral
open HullTuningTriangle HullTuningScales HullTuningDensity

def evaluateAt (e : Edge) (n U q : ℕ) (s : ℚ) : ℚ :=
  capValue {e with scale := s} n U q

def tune (e : Edge) (n U q : ℕ) (target S : ℚ) (k : ℕ) : ℚ :=
  HullBisection.scale (evaluateAt e n U q) target S k

private theorem determinant (e : Edge) {n : ℕ} (sq : D e=n) (nz : 0<n) :
    let F := frame e (Real.sqrt n)
    |F.tangent.1*F.normal.2-F.tangent.2*F.normal.1|=1 := by
  intro F
  have dn : (D e:ℝ)≠0 := by rw [sq];exact_mod_cast nz.ne'
  have rr : (Real.sqrt (n:ℝ))^2=(D e:ℝ) := by rw [sq];exact Real.sq_sqrt (by positivity)
  have sum : (D e:ℝ)=(e.dx:ℝ)^2+(e.dy:ℝ)^2 := by simp [D]
  have eq : F.tangent.1*F.normal.2-F.tangent.2*F.normal.1= -1 := by
    simp only [F,frame,Rat.cast_div,Rat.cast_neg]
    field_simp
    linear_combination -((e.dx:ℝ)^2+(e.dy:ℝ)^2)*rr+(D e:ℝ)*sum
  rw [eq]; norm_num

theorem accuracy (e : Edge) {n U V : ℕ} (sq : D e=n) (nz : 0<n)
    (bounds : Bounds (frame e (Real.sqrt n)) U) (shift : |(e.shift:ℝ)|≤1/4)
    {target S : ℚ} (Sp : 0<S) (Su : S≤1) (tp : 0≤target)
    (bracket : (target:ℝ) ≤ (S:ℝ)/(2:ℝ)^(V^2+14))
    (inside : ∀ z∈goodDraw, ∀ p∈tri (frame e (Real.sqrt n)) (S:ℝ) (z.1+e.shift) z.2,
       p.1^2+p.2^2≤(V:ℝ)^2) (q k b : ℕ) (Sbits : RationalClearanceBits.bounded S b) :
    let s := tune e n U q target S k
    0<s ∧ s≤S ∧ RationalClearanceBits.bounded s (b+(k+1)+(k+1)) ∧
    |weight (frame e (Real.sqrt n)) s-(target:ℝ)|≤
      1/(2:ℝ)^q + ((Real.sqrt n)/4)*(S:ℝ)/2^(k+1) := by
  let F := frame e (Real.sqrt n)
  let f := fun x:ℚ => weight F x
  have det := determinant e sq nz
  have length : 1≤F.length := by
    change 1≤Real.sqrt (n:ℝ)
    have v : (1:ℝ)≤(n:ℝ) := by exact_mod_cast nz
    simpa using Real.sqrt_le_sqrt v
  have fp : 0<F.length := by linarith
  have lo : f 0≤target := by simpa [f,zero F fp det] using (show (0:ℝ)≤(target:ℝ) by exact_mod_cast tp)
  have hi : (target:ℝ)≤f S := bracket.trans (lower_endpoint F V (by exact_mod_cast Sp.le) length shift det inside)
  have oracle (x:ℚ) (xp:0<x) (xu:x≤S) : |f x-(evaluateAt e n U q x:ℝ)|≤1/(2:ℝ)^q := by
    let e' : Edge := {e with scale:=x}
    have b' : Bounds (frame e' (Real.sqrt n)) U :=
      {bounds with scale:=by change |(x:ℝ)|≤1;rw [abs_of_nonneg (by exact_mod_cast xp.le)];exact_mod_cast xu.trans Su}
    have est:=HullOracle.accuracy e' sq nz b' xp shift q
    rw [evaluateAt,HullExecutable.correct]
    exact est
  have lip (x y:ℚ) (xs : 0≤x) (xy : x≤y) (_:y≤S) :
      f y-f x ≤ F.length/4*((y:ℝ)-x) :=
    (increasing_lipschitz F (by exact_mod_cast xs) (by exact_mod_cast xy) fp shift det).2.trans_eq (by ring)
  have pos:=HullBisection.scale_inside (evaluateAt e n U q) target Sp k
  exact ⟨pos.1,pos.2,HullBisection.scale_bits _ _ _ _ _ Sbits,
    HullBisection.error _ f target Sp (by positivity) oracle lo hi lip k⟩

end MostLikelyDelaunay.HullRationalTuning
