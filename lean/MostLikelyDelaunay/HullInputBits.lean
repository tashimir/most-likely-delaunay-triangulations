-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullEdgeBits

namespace MostLikelyDelaunay.HullInputBits
open HullEdgeBits HullClearEdge HullEdgePolynomial HullQuadraticMoments
open RationalClearance RationalClearanceBits

structure Size (e : Edge) (R b : ℕ) : Prop where
  ax : bounded e.ax b
  ay : bounded e.ay b
  dx : bounded e.dx b
  dy : bounded e.dy b
  shift : bounded e.shift b
  scale : bounded e.scale b
  radius : R ≤ 2^b

private theorem widen {x : ℚ} {b k : ℕ} (h : bounded x b) (l : b≤k) : bounded x k :=
  h.trans (Nat.pow_le_pow_right (by decide) l)

private theorem negBound {x : ℚ} {b : ℕ} (h : bounded x b) : bounded (-x) b := by
  simpa only [bounded,height,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,Int.natAbs_neg] using h

theorem leafBounds {e : Edge} {R b : ℕ} (s : Size e R b) :
    leaves (5*b+2) (arg e R) ∧ leaves (5*b+2) (pre e R) := by
  let w:=5*b+2
  have small {x : ℚ} (h : bounded x b) : bounded x w := widen h (by dsimp [w];omega)
  have num {x : ℚ} (h : bounded x 1) : bounded x w := widen h (by dsimp [w];omega)
  have negOne := num (x:=-1) (by unfold bounded;decide)
  have one := num (x:=1) (by unfold bounded;decide)
  have two := num (x:=2) (by unfold bounded;decide)
  have half := num (x:=1/2) (divide (show bounded (1:ℚ) 0 by unfold bounded;decide)
      (show bounded (2:ℚ) 1 by unfold bounded;decide))
  have negHalf := num (x:=-1/2) (divide (show bounded (-1:ℚ) 0 by unfold bounded;decide)
      (show bounded (2:ℚ) 1 by unfold bounded;decide))
  have de : bounded (D e) (b+b+(b+b)+1) := by
    simpa [D,pow_two] using plus (times_bound s.dx s.dx) (times_bound s.dy s.dy)
  have quot {z : ℚ} (h : bounded z b) : bounded (z/D e) w :=
    widen (divide h de) (by dsimp [w];omega)
  have r := PlacementCostExpr.nat_bounded s.radius
  have pref : bounded (2*(R:ℚ)^2*e.scale) w := by
    rw [pow_two]
    exact widen (times_bound (times_bound (show bounded (2:ℚ) 1 by unfold bounded;decide) (times_bound r r)) s.scale)
      (by dsimp [w];omega)
  have hx:=small s.dx; have hy:=small s.dy; have sx:=small s.ax; have sy:=small s.ay
  have hs:=small s.scale; have hd:=small s.shift; have hr:=small r
  have qx:=quot s.dx; have qy:=quot s.dy; have qn:=quot (negBound s.dx)
  change leaves w (arg e R) ∧ leaves w (pre e R)
  repeat' first | apply And.intro | assumption | exact trivial

private def count : Expression→ℕ
  | .c _ | .var _=>1
  | .add a c | .mul a c=>count a+count c

private theorem weight_count (b : ℕ) (a : Expression) : weight b a+15=count a*(b+16) := by
  induction a with
  | c _ | var _=>simp [weight,count]
  | add a t ha ht | mul a t ha ht=>simp only [weight,count,add_mul];omega

theorem coefficients {e : Edge} {R b : ℕ} (s : Size e R b) (k : ℕ) (f : Index) :
    bounded ((approximation e R k).coeff f)
      (width k (99*(5*b+18)-15) (7*(5*b+18)-15)) := by
  have a : count (arg e R)=99 := rfl
  have p : count (pre e R)=7 := rfl
  have h:=weight_count (5*b+2) (arg e R)
  have i:=weight_count (5*b+2) (pre e R)
  rw [a] at h;rw [p] at i
  obtain ⟨A,P⟩:=leafBounds s
  have Wa : weight (5*b+2) (arg e R)=99*(5*b+18)-15 := by omega
  have Wp : weight (5*b+2) (pre e R)=7*(5*b+18)-15 := by omega
  simpa only [Wa,Wp] using actual_coefficients e R k _ A P f

end MostLikelyDelaunay.HullInputBits
