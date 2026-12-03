-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace MostLikelyDelaunay.IncirclePolynomial

abbrev Point := ℝ × ℝ

noncomputable def normSq (p : Point) : ℝ := p.1^2 + p.2^2

noncomputable def dot (p z : Point) : ℝ := p.1*z.1 + p.2*z.2

noncomputable def orient (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

noncomputable def incircle (a b c d : Point) : ℝ :=
  normSq a*orient b c d - normSq b*orient a c d +
  normSq c*orient a b d - normSq d*orient a b c

theorem cofactor_sum (a b c d : Point) :
    orient b c d - orient a c d + orient a b d - orient a b c = 0 := by
  unfold orient
  ring

theorem cofactor_point (a b c d : Point) :
    orient b c d • a - orient a c d • b + orient a b d • c - orient a b c • d = 0 := by
  apply Prod.ext <;> simp [orient, smul_eq_mul] <;> ring

theorem shifted (a b c d : Point) (k : ℝ) :
    incircle a b c d = (normSq a-k)*orient b c d - (normSq b-k)*orient a c d +
      (normSq c-k)*orient a b d - (normSq d-k)*orient a b c := by
  unfold incircle orient
  ring

end MostLikelyDelaunay.IncirclePolynomial
