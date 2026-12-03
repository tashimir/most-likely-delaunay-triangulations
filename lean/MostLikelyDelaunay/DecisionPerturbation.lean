-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.DecisionReadout

namespace MostLikelyDelaunay.DecisionPerturbation

open IncirclePolynomial IncircleLinearization IncircleStability DecisionCell DecisionReadout

noncomputable def move (σ : ℝ) (v ζ : Point) : Point := σ • v + ζ

private theorem moved_box {σ τ R : ℝ} {v ζ : Point} (hσ : 0<σ) (hτ : τ≤1)
    (hv : Box (R+1) v) (hz : Box (σ*τ/32) ζ) : Box (σ*(R+2)) (move σ v ζ) := by
  have mono := mul_le_mul_of_nonneg_left hτ hσ.le
  have coord (x z : ℝ) (hx : |x|≤R+1) (hs : |z|≤σ*τ/32) : |σ*x+z|≤σ*(R+2) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hσ]
    linarith only [mul_le_mul_of_nonneg_left hx hσ.le,hs,mono,hσ]
  exact ⟨coord _ _ hv.1 hz.1, coord _ _ hv.2 hz.2⟩

private theorem projected_error {σ ρ : ℝ} {p v ζ : Point} (hp : normSq p=1)
    (hζ : Box ρ ζ) : |dot p (move σ v ζ)-σ*dot p v|≤2*ρ := by
  have eq : dot p (move σ v ζ)-σ*dot p v = dot p ζ := by
    simp [dot,move,smul_eq_mul]
    ring
  rw [eq]
  obtain ⟨h1,h2⟩ := unit_box hp
  unfold dot
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  have xx := mul_le_mul h1 hζ.1 (abs_nonneg _) zero_le_one
  have yy := mul_le_mul h2 hζ.2 (abs_nonneg _) zero_le_one
  linarith

theorem nonlarge_cell (k : Shape) {e t : ℝ} (he : e=1 ∨ e= -1) (ht : 0<t) (ht1 : t≤1/4)
    {σ τ R : ℝ} (hσ : 0<σ) (hτ : 0<τ) (hτ1 : τ≤1)
    (scale : σ*(R+2)^2 ≤ τ/320) (small : σ*(R+2)≤1)
    {u v w z ua va wa' za : Point}
    (hu : Box (R+1) u) (hv : Box (R+1) v) (hw : Box (R+1) w) (hz : Box (R+1) z)
    (hu' : Box (σ*τ/32) ua) (hv' : Box (σ*τ/32) va)
    (hw' : Box (σ*τ/32) wa') (hz' : Box (σ*τ/32) za) :
    let linear := value k t (dot east u) (dot (entry k e) v) (dot (side e) w) (dot (fourth e t) z)
    let exactValue := exactTest k e t (move σ u ua) (move σ v va) (move σ w wa') (move σ z za)
    |exactValue/σ-linear| < τ ∧ (τ < |linear| → (0<exactValue ↔ 0<linear)) := by
  intro linear exactValue
  obtain ⟨a,b,c,d⟩ := unit_sites k he t
  have hbu := moved_box hσ hτ1 hu hu'
  have hbv := moved_box hσ hτ1 hv hv'
  have hbw := moved_box hσ hτ1 hw hw'
  have hbz := moved_box hσ hτ1 hz hz'
  have ea := projected_error (σ := σ) (v := u) a hu'
  have eb := projected_error (σ := σ) (v := v) b hv'
  have ec := projected_error (σ := σ) (v := w) c hw'
  have ed := projected_error (σ := σ) (v := z) d hz'
  have safety : 160*(σ*(R+2))^2 + 3*(2*(σ*τ/32)) < σ*τ := by
    nlinarith only [mul_le_mul_of_nonneg_left scale hσ.le,mul_pos hσ hτ]
  refine ⟨(comparison k he ht ht1 hbu hbv hbw hbz small hσ ea eb ec ed).trans_lt
    ((div_lt_iff₀ hσ).2 (by linarith only [safety])), fun away => ?_⟩
  exact (sign_agreement k he ht ht1 hbu hbv hbw hbz small hσ ea eb ec ed safety.le away).2

theorem inward_shift (p z : Point) (hp : normSq p=1) (θ : ℝ) :
    dot p (z-θ • p) = dot p z-θ := by
  unfold normSq at hp
  simp [dot,smul_eq_mul]
  linear_combination -θ*hp

theorem box_of_radius {R : ℝ} {z : Point} (hR : 0≤R) (hz : normSq z≤R^2) : Box R z := by
  unfold normSq at hz
  exact ⟨abs_le_of_sq_le_sq (by linarith only [hz,sq_nonneg z.2]) hR,
    abs_le_of_sq_le_sq (by linarith only [hz,sq_nonneg z.1]) hR⟩

theorem velocity_box {R θ : ℝ} {p z : Point} (hp : normSq p=1)
    (hz : Box R z) (hθ : |θ|≤1/2) : Box (R+1) (z-θ • p) := by
  obtain ⟨hx,hy⟩ := unit_box hp
  have coord (a b : ℝ) (ha : |a|≤R) (hb : |b|≤1) : |a-θ*b|≤R+1 := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [ha, mul_le_mul hθ hb (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)]
  exact ⟨coord _ _ hz.1 hx,coord _ _ hz.2 hy⟩

theorem translated (a b c d o : Point) :
    incircle (a+o) (b+o) (c+o) (d+o) = incircle a b c d := by
  simp [incircle,orient,normSq]
  ring

noncomputable def turn (i j : ℝ) (a : Point) : Point := (i*a.1-j*a.2,j*a.1+i*a.2)

theorem rigid_frame (i j : ℝ) (unit : i^2+j^2=1) (a b c d o : Point) :
    incircle (turn i j a+o) (turn i j b+o) (turn i j c+o) (turn i j d+o) = incircle a b c d := by
  have N (p : Point) : normSq (turn i j p)=normSq p := by
    calc _ = (i^2+j^2)*normSq p := by unfold turn normSq; ring
         _ = _ := by rw [unit,one_mul]
  have O (p q r : Point) : orient (turn i j p) (turn i j q) (turn i j r)=orient p q r := by
    calc _ = (i^2+j^2)*orient p q r := by unfold turn orient; ring
         _ = _ := by rw [unit,one_mul]
  rw [translated]
  simp only [incircle,N,O]

end MostLikelyDelaunay.DecisionPerturbation
