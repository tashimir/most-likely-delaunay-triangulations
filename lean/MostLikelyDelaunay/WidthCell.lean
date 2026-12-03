-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.WidthCoordinates

namespace MostLikelyDelaunay.WidthCell
open GridCurves CellRealization RationalClearanceBits StabilityPrecision

private theorem lower {a : ℚ} {B : ℕ} (bd : bounded a B) (pos : a≠0) :
    1/(2:ℚ)^B ≤ |a| := by
  obtain ⟨_,den⟩ := max_le_iff.mp bd
  have nz : a.num≠0 := Rat.num_ne_zero.mpr pos
  have num : (1:ℚ) ≤ |(a.num:ℚ)| := by
    rw [←Int.cast_abs,←Int.natCast_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr nz
  have den' : (a.den:ℚ) ≤ (2:ℚ)^B := by exact_mod_cast den
  calc
    1/(2:ℚ)^B ≤ 1/(a.den:ℚ) := one_div_le_one_div_of_le (by exact_mod_cast a.pos) den'
    _ ≤ |(a.num:ℚ)|/(a.den:ℚ) := div_le_div_of_nonneg_right num (by positivity)
    _ = |a| := by
      rw [←abs_of_pos (show (0:ℚ)<a.den by exact_mod_cast a.pos),←abs_div,Rat.num_div_den]

private def transverse (d : Dir) (x : Point) : ℚ :=
  match d with | .east | .west => x.2 | .north | .south => x.1

private theorem transverse_bound (d : Dir) {x : Point} {B : ℕ} (hx : pointBound x B) :
    bounded (transverse d x) B := by cases d <;> first | exact hx.1 | exact hx.2

theorem parameter (c : Cell) {B : ℕ} (ht : 0<c.t)
    (input : ∀ p∈vertices c,pointBound p B) : 1/(2:ℚ)^(2*B+2) ≤ c.t := by
  let a:=place c (unit .east)
  let d:=place c (fourth c.shape c.t)
  let v:=transverse c.dir d-transverse c.dir a
  let h:=2*c.t/(1+c.t^2)
  have hpos : 0<h := by dsimp [h];positivity
  have hsmall : h≤2*c.t := by
    apply div_le_self (by positivity) (by nlinarith only [sq_nonneg c.t])
  have sq : v^2=h^2 := by
    cases hd : c.dir <;> cases hs : c.shape <;>
      simp [v,h,a,d,transverse,place,shift,unit,rotate,fourth,sign,hd,hs] <;> ring
  have eq : |v|=h := by nlinarith only [sq,sq_abs v,abs_nonneg v,hpos]
  have ba:=input a (by simp [a,vertices,localSites])
  have bd:=input d (by simp [d,vertices,localSites])
  have vb : bounded v (B+B+1) := minus (transverse_bound _ bd) (transverse_bound _ ba)
  have ne : v≠0 := fun hz=>by rw [hz,abs_zero] at eq; linarith only [eq,hpos]
  have lo:=lower vb ne
  rw [eq] at lo
  have same : 2*B+2=(B+B+1)+1 := by omega
  rw [same,pow_succ]
  calc 1/((2:ℚ)^(B+B+1)*2) = (1/(2:ℚ)^(B+B+1))/2 := by ring
       _ ≤ c.t := by linarith only [lo,hsmall]

theorem common_scale (cells : List Cell) {B R T : ℕ} {r τ : ℚ}
    (hp : ∀ c∈cells,∀ p∈vertices c,pointBound p B) (ht : ∀ c∈cells,0<c.t)
    (hr : 0≤r) (cap : bounded r R) (good : 0<τ) (tol : bounded τ T) :
    let U:=2*B+2+T
    let σ:ℝ:=dyadic B (R+2) U
    0<σ ∧ ((2:ℝ)^(certBits B))^2*(σ*((r:ℝ)+2))<1 ∧
      320*σ*((r:ℝ)+2)^2≤(τ:ℝ) ∧
      ∀ c∈cells,2*(σ*((r:ℝ)+2))≤(c.t:ℝ)/800 := by
  let U:=2*B+2+T
  have rr : (r:ℝ)+2≤(2:ℝ)^(R+2) := by
    have denom : (1:ℚ)≤r.den := by exact_mod_cast r.pos
    have num : (r.num:ℚ)≤(2:ℚ)^R := by
      obtain ⟨lim,_⟩:=max_le_iff.mp cap
      exact_mod_cast (Int.le_natAbs.trans (Int.ofNat_le.mpr lim))
    have bound : r≤(2:ℚ)^R := by
      rw [←Rat.num_div_den r]
      apply (div_le_iff₀ (by positivity)).2
      exact num.trans (le_mul_of_one_le_right (by positivity) denom)
    have bound' : (r:ℝ)≤(2:ℝ)^R := by exact_mod_cast bound
    rw [pow_add];norm_num
    linarith only [bound',one_le_pow₀ (n:=R) (by norm_num : (1:ℝ)≤2)]
  have wide (k : ℕ) (hk : k≤U) : 1/(2:ℚ)^U≤1/2^k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have tol' := (wide T (by dsimp [U];omega)).trans (lower tol good.ne')
  rw [abs_of_pos good] at tol'
  have castLow {u : ℚ} (low : 1/(2:ℚ)^U≤u) : 1/(2:ℝ)^U≤(u:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).2 low
  have tolR := castLow tol'
  have hrR : (0:ℝ)≤r := by exact_mod_cast hr
  have basic:=all_budgets (B:=B) hrR rr tolR (le_refl (1/(2:ℝ)^U))
  refine ⟨basic.1,basic.2.2.1,basic.2.2.2.1,?_⟩
  intro c hc
  have cQ := (wide (2*B+2) (by dsimp [U];omega)).trans (parameter c (ht c hc) (hp c hc))
  have cR := castLow cQ
  exact (all_budgets (B:=B) hrR rr tolR cR).2.2.2.2.2

end MostLikelyDelaunay.WidthCell
