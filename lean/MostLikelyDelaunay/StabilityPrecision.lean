-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.StabilityFaces
import MostLikelyDelaunay.CompletionTheorem

namespace MostLikelyDelaunay.StabilityPrecision
open IncirclePolynomial StabilityBounds StabilityFaces RationalClearanceBits

private def x (i : L) : Expr (L×Bool) := .var (i,false)
private def y (i : L) : Expr (L×Bool) := .var (i,true)
private def O (a b c : L) : Expr (L×Bool) :=
  .sub (.mul (.sub (x b) (x a)) (.sub (y c) (y a))) (.mul (.sub (y b) (y a)) (.sub (x c) (x a)))
private def Q (i : L) : Expr (L×Bool) := .add (.mul (x i) (x i)) (.mul (y i) (y i))
private def D (a b c j : L) : Expr (L×Bool) :=
  .sub (.add (.sub (.mul (Q a) (O b c j)) (.mul (Q b) (O a c j))) (.mul (Q c) (O a b j))) (.mul (Q j) (O a b c))
private def coord (p : L → A×A) (z : L×Bool) := if z.2 then (p z.1).2 else (p z.1).1

def certBits (B : ℕ) := 100*(B+1)
theorem preserves_strict {p : L → GridCurves.Point} {q : Sites L} {B : ℕ} {δ : ℝ}
    (bound : ∀ i,pointBound (p i) B)
    (moves : ∀ i, |(q i).1-((p i).1:ℝ)|≤δ ∧ |(q i).2-((p i).2:ℝ)|≤δ)
    (hd : 0≤δ) (small : δ≤1) (safe : ((2:ℝ)^(certBits B))^2*δ<1) :
    Preserves (GridCurves.realPoint ∘ p) q := by
  have bnd (z : L×Bool) : bounded (coord p z) B := by
    obtain ⟨i,j⟩:=z;cases j <;> first | exact (bound i).1 | exact (bound i).2
  have mov (z : L×Bool) : |coord q z-((coord p z:ℚ):ℝ)|≤δ := by
    obtain ⟨i,j⟩:=z;cases j <;> first | exact (moves i).1 | exact (moves i).2
  constructor
  · intro a b c hn
    have cap : (O a b c).bits B≤certBits B := by simp [certBits,O,x,y,Expr.bits]; omega
    have nz : (O a b c).eval (coord p)≠0 := by
      change GridCurves.orient (p a) (p b) (p c)≠0
      intro zero;apply hn;exact (GridCurves.orient_real ..).trans (by rw [zero];norm_num)
    have v:=preserves bnd mov hd small safe (O a b c) cap nz
    change sameSign (orient (GridCurves.realPoint _) (GridCurves.realPoint _) (GridCurves.realPoint _)) _
    rw [GridCurves.orient_real]
    exact v
  · intro a b c j hn
    have cap : (D a b c j).bits B≤certBits B := by simp [certBits,D,Q,O,x,y,Expr.bits]; omega
    have da : (D a b c j).eval (coord p)=GridCurves.incircle (p a) (p b) (p c) (p j) := by
      simp [D,Q,O,x,y,Expr.eval,coord,GridCurves.incircle,GridCurves.normSq,GridCurves.orient,pow_two]
    have db : (D a b c j).eval (coord q)=test q a b c j := by
      simp [D,Q,O,x,y,Expr.eval,coord,test,incircle,normSq,orient,pow_two]
    have nz : (D a b c j).eval (coord p)≠0 := by
      rw [da]; intro zero;apply hn;exact (GridCurves.incircle_real ..).trans (by rw [zero];norm_num)
    have v:=preserves bnd mov hd small safe (D a b c j) cap nz
    rw [da,db] at v
    change sameSign (incircle (GridCurves.realPoint _) (GridCurves.realPoint _) (GridCurves.realPoint _) (GridCurves.realPoint _)) _
    rwa [GridCurves.incircle_real]

def exponent (B BR BT : ℕ) := certBits B+certBits B+BR+BR+BT+10

theorem scale {B BR BT : ℕ} {R τ : ℝ} (hr : 0≤R) (cap : R+2≤(2:ℝ)^BR) (tol : 1/(2:ℝ)^BT ≤ τ) :
    let σ : ℝ := 1/2^(exponent B BR BT)
    0<σ ∧ σ*(R+2)≤1 ∧ ((2:ℝ)^(certBits B))^2*(σ*(R+2))<1 ∧ 320*σ*(R+2)^2≤τ := by
  let u : ℝ := 2^(certBits B)
  let v : ℝ := 2^BR
  let t : ℝ := 2^BT
  have u1 : 1≤u := one_le_pow₀ (by norm_num)
  have v1 : 1≤v := one_le_pow₀ (by norm_num)
  have t1 : 1≤t := one_le_pow₀ (by norm_num)
  have small : R+2≤v := cap
  have low : 0≤R+2 := by linarith
  have uv : 1≤u^2 := one_le_pow₀ u1
  have vv : 1≤v^2 := one_le_pow₀ v1
  have uvv := one_le_mul_of_one_le_of_one_le uv vv
  have vd : R+2 ≤ v^2 := small.trans (by nlinarith only [v1,mul_nonneg (by linarith only [v1] : 0≤v-1) (by linarith only [v1] : 0≤v)])
  have cm : (R+2)^2≤v^2 := pow_le_pow_left₀ low small _
  have pv : 0<u^2*v^2*t*1024 := by positivity
  have den : (2:ℝ)^exponent B BR BT = u^2*v^2*t*1024 := by
    simp only [exponent,pow_add,u,v,t,pow_two]; norm_num; ring
  dsimp only
  rw [den]
  constructor
  · positivity
  have vvt := le_mul_of_one_le_right (by positivity : 0≤u^2*v^2) t1
  have vu := le_mul_of_one_le_left (by positivity : 0≤v^2) uv
  constructor
  · rw [one_div_mul_eq_div,div_le_iff₀ pv]
    nlinarith only [vd,vu,vvt,uvv]
  constructor
  · change u^2*(1/(u^2*v^2*t*1024)*(R+2))<1
    rw [one_div_mul_eq_div,mul_div_assoc',div_lt_iff₀ pv]
    nlinarith only [mul_le_mul_of_nonneg_left vd (sq_nonneg u),vvt,uvv]
  · apply le_trans _ tol
    change 320*(1/(u^2*v^2*t*1024))*(R+2)^2≤1/t
    have pe : 0<t := by linarith
    field_simp
    nlinarith only [cm,vu,vv]

end MostLikelyDelaunay.StabilityPrecision
