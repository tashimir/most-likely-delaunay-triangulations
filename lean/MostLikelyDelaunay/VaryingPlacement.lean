-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.VaryingMarks
import MostLikelyDelaunay.Diffuse

namespace MostLikelyDelaunay.VaryingPlacement
open OrthogonalVisibility GeometryLabels GeometryFields GridCurves
open GeometryFieldCost StabilityJitter StabilityPrecision VaryingMarks
open MeasureTheory Strip IncircleStability CellRealization

def ideal {n : ℕ} (p : Fin n→Point) (marks : List Mark) (s : ℚ) (i : Fin n) :=
  p i+s • shift marks (p i)

def centres {n : ℕ} (p : Fin n→Point) (marks : List Mark) (s τ : ℚ) :=
  unitCenters (ideal p marks s) s τ

def residual {n : ℕ} (p : Fin n→Point) (marks : List Mark) (s τ : ℚ) (i : Fin n) :=
  GenericCentres.reconstruct s (centres p marks s τ i)-ideal p marks s i

noncomputable def observed {n : ℕ} (p : Fin n→Point) (marks : List Mark) (s τ : ℚ)
    (w : Fin n→ℂ) (i : Fin n) :=
  complexOf (GenericCentres.reconstruct s (centres p marks s τ i))+(s:ℝ) • w i

theorem scaled {n : ℕ} (p : Fin n→Point) (marks : List Mark) (s τ : ℚ)
    (w : Fin n→ℂ) (i : Fin n) :
    observed p marks s τ w i=(s:ℝ) • (complexOf (centres p marks s τ i)+w i) :=by
  apply Complex.ext <;> simp [observed,GenericCentres.reconstruct,complexOf]

theorem residual_bound {n : ℕ} (p : Fin n→Point) (marks : List Mark) {s τ : ℚ}
    (hs : 0<s) (ht : 0<τ) (i : Fin n) :
    Box ((s:ℝ)*τ/32) (realPoint (residual p marks s τ i)) :=by
  have h:=real_box ((unit_spec (ideal p marks s) hs ht).2.2 i)
  simpa only [realPoint,Prod.fst_sub,Prod.snd_sub,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,
    Rat.cast_ofNat,Box,residual,centres] using h

theorem displacement {n : ℕ} (p : Fin n→Point) (marks : List Mark) (s τ : ℚ)
    (w : Fin n→ℂ) (i : Fin n) :
    observed p marks s τ w i-complexOf (p i)=
      (s:ℝ) • (w i+complexOf (shift marks (p i))) + complexOf (residual p marks s τ i) :=by
  apply Complex.ext <;> simp [observed,residual,ideal,complexOf,smul_eq_mul] <;> ring

theorem nonlarge {n : ℕ} (p : Fin n→Point) (marks : List Mark)
    (fields : ∀ m∈marks,|m.2|<1/2) {s τ : ℚ} (hs:0<s) (ht:0<τ) (hτ:τ≤1)
    (w : Fin n→ℂ) {R : ℝ} (i : Fin n) (small : ‖w i‖≤R) :
    ‖observed p marks s τ w i-complexOf (p i)‖<(s:ℝ)*(R+2) :=by
  have pos:(0:ℝ)<s:=by exact_mod_cast hs
  have lt1:(τ:ℝ)≤1:=by exact_mod_cast hτ
  have fld:=radius marks (p i) fields
  have jit:=residual_bound p marks hs ht i
  have j :=(Complex.norm_le_abs_re_add_abs_im (complexOf (residual p marks s τ i))).trans (add_le_add jit.1 jit.2)
  rw [displacement]
  have bound:=norm_add_le ((s:ℝ) • (w i+complexOf (shift marks (p i)))) (complexOf (residual p marks s τ i))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos] at bound
  have step:=mul_le_mul_of_nonneg_left (norm_add_le (w i) (complexOf (shift marks (p i)))) pos.le
  nlinarith only [bound,step,j,mul_le_mul_of_nonneg_left small pos.le,
    mul_lt_mul_of_pos_left fld pos,mul_le_mul_of_nonneg_left lt1 pos.le,pos]

theorem certificates {n : ℕ} (p : Fin n→Point) (marks : List Mark) (fields : ∀ m∈marks,|m.2|<1/2)
    {B : ℕ} (hp : ∀ i,RationalClearanceBits.pointBound (p i) B)
    {s τ : ℚ} (hs:0<s) (ht:0<τ) (hτ:τ≤1) (w : Fin n→ℂ) {R : ℝ} (hr : 0≤R)
    (coarse : (s:ℝ)*(R+2)≤1) (safe : ((2:ℝ)^certBits B)^2*((s:ℝ)*(R+2))<1) :
    let J:={i : Fin n // ‖w i‖≤R}
    StabilityFaces.Preserves (fun i : J=>realPoint (p i.val))
      (fun i : J=>((observed p marks s τ w i.val).re,(observed p marks s τ w i.val).im)) :=by
  dsimp only
  apply preserves_strict (p:=fun i : {i : Fin n // ‖w i‖≤R}=>p i.val) (fun i=>hp i.val) _ (by positivity) coarse safe
  intro i
  let v:=observed p marks s τ w i.val-complexOf (p i.val)
  have q:= (nonlarge p marks fields hs ht hτ w i.val i.property).le
  exact ⟨(Complex.abs_re_le_norm v).trans q,(Complex.abs_im_le_norm v).trans q⟩

theorem cell_error {n : ℕ} (p : Fin n→Point) (marks : List Mark)
    (fields : ∀ m∈marks,|m.2|<1/2) {s τ : ℚ} (hs:0<s) (ht:0<τ) (hτ:τ≤1)
    (w : Fin n→ℂ) {R : ℝ} (c : Cell) (par : 0<c.t ∧ c.t<1/4)
    (index : Fin 4→Fin n) (chart : ∀ i,p (index i)=site c i)
    (small : ∀ i,‖w (index i)‖≤R) (scale : (s:ℝ)*(R+2)^2≤τ/320) (coarse : (s:ℝ)*(R+2)≤1) :
    let P (i) := ((observed p marks s τ w (index i)).re,(observed p marks s τ w (index i)).im)
    let Γ := (-GeometryArea.hand c/4)*IncirclePolynomial.incircle (P 0) (P 1) (P 2) (P 3)
    let Λ := VaryingNearTie.score c (fun i=>complexOf (shift marks (p (index i)))) (w ∘ index)
    |Γ/(s:ℝ)-Λ|<τ ∧ ((τ:ℝ) < |Λ| → (0<Γ ↔ 0<Λ)) :=by
  intro P Γ Λ
  let V (i) :=vel (w (index i)) (complexOf (shift marks (p (index i))))
  let Z (i) :=realPoint (residual p marks s τ (index i))
  have move (i) : P i=realPoint (site c i)+DecisionPerturbation.move s (V i) (Z i) :=by
    rw [←chart]
    have h:=displacement p marks s τ w (index i)
    apply Prod.ext
    · have e:=congrArg Complex.re h
      simpa [P,V,Z,realPoint,complexOf,DecisionPerturbation.move,vel,smul_eq_mul,mul_add,sub_eq_iff_eq_add,add_comm,add_left_comm,add_assoc] using e
    · have e:=congrArg Complex.im h
      simpa [P,V,Z,realPoint,complexOf,DecisionPerturbation.move,vel,smul_eq_mul,mul_add,sub_eq_iff_eq_add,add_comm,add_left_comm,add_assoc] using e
  have vb (i) : Box (R+1) (V i) :=by
    let y:=w (index i)+complexOf (shift marks (p (index i)))
    have h:= (norm_add_le _ _).trans (add_le_add (small i) (radius marks (p (index i)) fields).le)
    have coarse':‖y‖≤R+1 :=by change ‖y‖≤R+1/2 at h;linarith
    exact ⟨(Complex.abs_re_le_norm y).trans coarse',(Complex.abs_im_le_norm y).trans coarse'⟩
  have est:=VaryingError.at_world c par P V Z (by exact_mod_cast hs)
    (by exact_mod_cast ht) (by exact_mod_cast hτ) scale coarse move vb (fun i=>residual_bound p marks hs ht _)
  have same : GeometryLinear.linear c V=Λ :=VaryingNearTie.geometric ..
  rw [same] at est
  change |Γ/(s:ℝ)-Λ|<τ at est
  refine ⟨est,?_⟩
  have pos:(0:ℝ)<s:=by exact_mod_cast hs
  intro gap
  obtain ⟨l,r⟩:=abs_lt.mp est
  rcases lt_abs.mp gap with a|b
  · have gp:0<Γ/(s:ℝ):=by linarith
    have gpos:0<Γ:=by rcases div_pos_iff.mp gp with a|a <;> linarith
    exact iff_of_true gpos (by linarith)
  · have gn:Γ/(s:ℝ)<0:=by linarith
    have gneg:Γ<0:=by rcases div_neg_iff.mp gn with a|a <;> linarith
    exact iff_of_false (by linarith) (by linarith)

end MostLikelyDelaunay.VaryingPlacement
