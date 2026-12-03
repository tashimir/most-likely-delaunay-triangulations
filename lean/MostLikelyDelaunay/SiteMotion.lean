-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GeometryFieldSigns
import MostLikelyDelaunay.StabilityJitter
import MostLikelyDelaunay.StabilityScale

namespace MostLikelyDelaunay.SiteMotion
open GeometryFields IncircleStability GeometryLabels StabilityCompletion
open StabilityFaces StabilityPrecision

def shifted (xs : List GridCurves.Point) (off : Label xs→GridCurves.Point) (σ : ℚ) (i : Label xs) :=
  xs.get i + σ • off i

def cent (xs : List GridCurves.Point) (off : Label xs→GridCurves.Point) (σ τ : ℚ) :=
  StabilityJitter.adjust (shifted xs off σ) (σ*τ/32)

def jit (xs : List GridCurves.Point) (off : Label xs→GridCurves.Point) (σ τ : ℚ) (i : Label xs) :=
  cent xs off σ τ i - shifted xs off σ i

theorem centers (xs : List GridCurves.Point) (off : Label xs→GridCurves.Point) (σ τ : ℚ) (i : Label xs) :
    cent xs off σ τ i=xs.get i + σ • off i + jit xs off σ τ i := by
  simp [jit,shifted]

theorem tiny (xs : List GridCurves.Point) (off : Label xs→GridCurves.Point)
    {σ τ : ℚ} (hs : 0<σ) (ht : 0<τ) (i : Label xs) :
    Box ((σ:ℝ)*(τ:ℝ)/32) (GridCurves.realPoint (jit xs off σ τ i)) := by
  have h:=StabilityJitter.real_box ((StabilityJitter.adjust_spec (shifted xs off σ)
    (show 0<σ*τ/32 by positivity)).2.2 i)
  simpa [jit,cent,GridCurves.realPoint,Box] using h

theorem noisy (xs : List GridCurves.Point) (off : Label xs→GridCurves.Point)
    {σ τ : ℚ} (hs : 0<σ) (ht : 0<τ) (ht1 : τ≤1) {R : ℝ}
    (x : Label xs→ℂ) (i : Label xs) (small : ‖x i‖≤R) (field : Box 1 (GridCurves.realPoint (off i))) :
    Box ((σ:ℝ)*(R+2)) (Mode.design (cent xs off σ τ) σ x i-GridCurves.realPoint (xs.get i)) := by
  have tiny' := tiny xs off hs ht i
  have eq : Mode.design (cent xs off σ τ) σ x i-GridCurves.realPoint (xs.get i) =
      DecisionPerturbation.move σ (vel (x i) (complexOf (off i))) (GridCurves.realPoint (jit xs off σ τ i)) := by
    unfold Mode.design
    conv_lhs => rw [centers xs off σ τ i]
    rw [GeometryFieldTests.design_identity,add_sub_cancel_left]
  rw [eq]
  have vp : Box (R+1) (vel (x i) (complexOf (off i))) :=
    ⟨(abs_add_le ..).trans (add_le_add ((Complex.abs_re_le_norm _).trans small) field.1),
      (abs_add_le ..).trans (add_le_add ((Complex.abs_im_le_norm _).trans small) field.2)⟩
  have pos : 0<(σ:ℝ) := by exact_mod_cast hs
  have one : (τ:ℝ)≤1 := by exact_mod_cast ht1
  have bound (v z : ℝ) (hv : |v|≤R+1) (hz : |z|≤(σ:ℝ)*(τ:ℝ)/32) : |(σ:ℝ)*v+z|≤(σ:ℝ)*(R+2) := by
    apply (abs_add_le ..).trans;rw [abs_mul,abs_of_pos pos]
    linarith only [mul_le_mul_of_nonneg_left hv pos.le,mul_le_mul_of_nonneg_left one pos.le,hz,pos]
  exact ⟨bound _ _ vp.1 tiny'.1,bound _ _ vp.2 tiny'.2⟩

theorem confined {ps cs : List GridCurves.Point} {L : Type*} (idx : L→Labels ps cs)
    (off : Labels ps cs→GridCurves.Point) (field : ∀ i,Box 1 (GridCurves.realPoint (off i)))
    {BR BT : ℕ} {R d : ℝ} {τ : ℚ} (ht : 0<τ) (ht1 : τ≤1)
    (hr : 0≤R) (cap : R+2≤(2:ℝ)^BR) (tol : 1/(2:ℝ)^BT≤(τ:ℝ)) (md : 1/(2:ℝ)^BT≤d)
    (x : Labels ps cs→ℂ) (h : ∀ i,‖x (idx i)‖≤R) :
    let σ:= dyadic (CompletionTheorem.bitTime ps cs) BR BT
    let q i:=Mode.design (cent (CompletionTheorem.output ps cs) off σ τ) σ x (idx i)
    Preserves (fun i=>base ps cs (idx i)) q ∧
      ∀ i,LocalCircumdisk.radius (q i-base ps cs (idx i))≤1/800 ∧
        LocalCircumdisk.radius (q i-base ps cs (idx i))≤d/800 := by
  intro σ q
  have pos : 0<σ := by dsimp [σ,dyadic];positivity
  exact StabilityPrecision.confined idx q hr cap tol md
    (fun i=>noisy _ off pos ht ht1 x (idx i) (h i) (field _))

end MostLikelyDelaunay.SiteMotion
