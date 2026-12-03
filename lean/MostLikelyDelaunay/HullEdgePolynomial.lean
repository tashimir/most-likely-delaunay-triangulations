-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullQuadraticMoments
import MostLikelyDelaunay.HullConditional

namespace MostLikelyDelaunay.HullEdgePolynomial
open HullQuadraticMoments HullCapIntegral IncirclePolynomial NormalCDF
open TaylorBounds MeasureTheory MvPolynomial HullCubature

structure Edge where
  ax : ℚ
  ay : ℚ
  dx : ℚ
  dy : ℚ
  shift : ℚ
  scale : ℚ

def D (e : Edge) := e.dx^2+e.dy^2

noncomputable def frame (e : Edge) (r : ℝ) : Frame where
  offset:=(e.ax,e.ay)
  length:=r
  tangent:=(r*(e.dx/D e:ℚ),r*(e.dy/D e:ℚ))
  normal:=(r*(e.dy/D e:ℚ),r*(-e.dx/D e:ℚ))
  shift:=e.shift
  scale:=e.scale

inductive Expression where
  | c : ℚ→Expression
  | var : Fin 5→Expression
  | add : Expression→Expression→Expression
  | mul : Expression→Expression→Expression

namespace Expression
def degree : Expression→ℕ
  | c _=>0 | var _=>1 | add a b=>max a.degree b.degree | mul a b=>a.degree+b.degree
noncomputable def poly : Expression→Poly
  | c a=>C a | var i=>X i | add a b=>a.poly+b.poly | mul a b=>a.poly*b.poly
noncomputable def value (x : Fin 5→ℝ) : Expression→ℝ
  | c a=>a | var i=>x i | add a b=>a.value x+b.value x | mul a b=>a.value x*b.value x
theorem degree_bound (a : Expression) : a.poly.totalDegree≤a.degree := by
  induction a with
  | c q=>simp [poly,degree]
  | var i=>simp [poly,degree]
  | add a b ha hb=>exact (totalDegree_add ..).trans (max_le_max ha hb)
  | mul a b ha hb=>exact (totalDegree_mul ..).trans (Nat.add_le_add ha hb)
theorem eval (a : Expression) (r : ℝ) (x : Fin 4→ℝ) :
    ev a.poly r x=a.value (Fin.cons r x) := by
  induction a with
  | c q=>simp [ev,poly,value]
  | var i=>simp [ev,poly,value]
  | add a b ha hb=>simpa [ev,poly,value] using congrArg₂ (·+·) ha hb
  | mul a b ha hb=>simpa [ev,poly,value] using congrArg₂ (·*·) ha hb
end Expression

open Expression
local infixl:65 " ⊞ " => Expression.add
local infixl:70 " ⊠ " => Expression.mul
private def neg (x : Expression) := c (-1) ⊠ x
private def sub (a b : Expression) := a ⊞ neg b
private def H (R : ℕ) := c R ⊠ var 1
private def V (R : ℕ) := c R ⊠ sub (c 2 ⊠ var 2) (c 1)
private def coord (a t n : ℚ) (e : Edge) (R : ℕ) :=
  c a ⊞ (sub (c 1) (var 3) ⊠ sub (var 4) (c (1/2)) ⊠ c t) ⊞
  (var 3 ⊠ c e.scale ⊠ var 0 ⊠ (H R ⊠ c (n/D e) ⊞ V R ⊠ c (t/D e)))
private def sq (a : Expression) := a ⊠ a
@[local simp] private theorem cons_two (r : ℝ) (x : Fin 4→ℝ) : (Fin.cons r x : Fin 5→ℝ) 2=x 1 := rfl
@[local simp] private theorem cons_three (r : ℝ) (x : Fin 4→ℝ) : (Fin.cons r x : Fin 5→ℝ) 3=x 2 := rfl
@[local simp] private theorem cons_four (r : ℝ) (x : Fin 4→ℝ) : (Fin.cons r x : Fin 5→ℝ) 4=x 3 := rfl
def arg (e : Edge) (R : ℕ) :=
  c (-1/2) ⊠ (sq (sub (H R) (c e.shift)) ⊞ sq (V R) ⊞
    sq (coord e.ax e.dx e.dy e R) ⊞ sq (coord e.ay e.dy (-e.dx) e R))
def pre (e : Edge) (R : ℕ) :=
  c (2*(R:ℚ)^2*e.scale) ⊠ var 0 ⊠ H R ⊠ sub (c 1) (var 3)

private theorem coord_val (a t n : ℚ) (e : Edge) (R : ℕ) {r : ℝ}
    (rr : r^2=(D e:ℝ)) (d : D e≠0) (x : Fin 4→ℝ) :
    (coord a t n e R).value (Fin.cons r x)=
    loc a (r*(t/D e:ℚ)) (r*(n/D e:ℚ)) r e.scale R x := by
  have dd : (D e:ℝ)≠0 := by exact_mod_cast d
  simp [coord,Expression.value,sub,neg,H,V,loc,height,lateral]
  field_simp
  linear_combination (-(1-x 2)*(x 3-1/2)*(t:ℝ)*2)*rr

theorem argument (e : Edge) (R : ℕ) {r : ℝ} (rr : r^2=(D e:ℝ)) (d : D e≠0) (x : Fin 4→ℝ) :
    ev (arg e R).poly r x= -exponent (frame e r) R x := by
  rw [Expression.eval]
  simp only [arg,Expression.value,sq,coord_val _ _ _ _ _ rr d]
  simp [sub,neg,H,V,Expression.value,exponent,frame,height,lateral];ring

theorem pref (e : Edge) (R : ℕ) (r : ℝ) (x : Fin 4→ℝ) :
    ev (pre e R).poly r x=prefactor (frame e r) R 1 x := by
  rw [Expression.eval]
  simp [pre,H,sub,neg,Expression.value,prefactor,frame,height];ring

noncomputable def taylor (p : Poly) (k : ℕ) : Poly :=
  ∑ i∈Finset.range (k+1), C ((i.factorial:ℚ)⁻¹)*p^i

private theorem taylor_eval (p : Poly) (k : ℕ) (r : ℝ) (x : Fin 4→ℝ) :
    ev (taylor p k) r x=partialExp k (ev p r x) := by
  simp [ev,taylor,partialExp,MvPolynomial.eval₂_sum,div_eq_mul_inv,mul_comm]

noncomputable def approximation (e : Edge) (R k : ℕ) : Poly :=
  (pre e R).poly*taylor (arg e R).poly k

theorem degrees (e : Edge) (R k : ℕ) : (approximation e R k).totalDegree ≤ 3+k*6 := by
  have a : (arg e R).poly.totalDegree≤6 := (arg e R).degree_bound
  have p : (pre e R).poly.totalDegree≤3 := (pre e R).degree_bound
  apply (totalDegree_mul ..).trans (Nat.add_le_add p _)
  apply totalDegree_finsetSum_le
  intro i hi
  have h:=totalDegree_mul (C ((i.factorial:ℚ)⁻¹)) ((arg e R).poly^i)
  simp only [totalDegree_C,zero_add] at h
  exact h.trans ((totalDegree_pow ..).trans (Nat.mul_le_mul (by simpa using hi) a))

theorem integral (e : Edge) (R k : ℕ) {r : ℝ} (rr : r^2=(D e:ℝ)) (d : D e≠0) :
    let c:=reduce (D e) (approximation e R k)
    (∫ x,prefactor (frame e r) R (alpha^4) x*partialExp k (-exponent (frame e r) R x) ∂box)=
      alpha^4*((c.1:ℝ)+r*(c.2:ℝ)) := by
  dsimp only
  rw [←integral_reduced _ _ rr,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have eq : ev (approximation e R k) r x =
      ev (pre e R).poly r x * ev (taylor (arg e R).poly k) r x := by simp [ev,approximation]
  rw [eq,taylor_eval,argument e R rr d,pref]
  unfold prefactor
  ring

end MostLikelyDelaunay.HullEdgePolynomial
