-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.VaryingMachine
import MostLikelyDelaunay.VaryingScores

namespace MostLikelyDelaunay.PlacementStability
open GridCurves CellRealization GeometryFields GeometryLabels
open GeometryFieldCost VaryingBudget VaryingPlacement VaryingNearTie
open VaryingMarks MeasureTheory Strip StabilityFaces RationalClearanceBits
open StabilityPrecision

def threshold {n} (p : Fin n→Point) (ms : List Mark) (j : Fin 4→Fin n) :=
  fun i => complexOf (shift ms (p (j i)))

theorem local_stability {J : Type*} [Fintype J] {n B R T : ℕ}
    (p : Fin n→Point) (ms : List Mark) (cells : J→Cell) (atSite : J→Fin 4→Fin n)
    (four : ∀ j,Function.Injective (atSite j)) (read : ∀ j i,p (atSite j i)=site (cells j) i)
    (param : ∀ j,0<(cells j).t ∧ (cells j).t<1/4)
    (baseWidth : ∀ i,pointBound (p i) B) (fieldWidth : ∀ m∈ms,bounded m.2 B)
    (fields : ∀ m∈ms,|m.2|<1/2) (r τ : ℚ) (hr:1≤r) (hτ:0<τ) (ht:τ<1)
    (br:bounded r R) (bt:bounded τ T) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {G : ℝ} (hg:0≤G) (strips:BoundedStrips ν G) :
    let σ:=dyadic B (R+2) T
    let K:ℝ:=2^certBits B
    let μ:=centres p ms σ τ
    let X (w : Fin n→ℂ) (i : Fin n):=observed p ms σ τ w i
    let pos (w : Fin n→ℂ) (i : Fin n) := ((X w i).re,(X w i).im)
    let Λ (w : Fin n→ℂ) (j : J):=score (cells j) (threshold p ms (atSite j)) (w ∘ atSite j)
    let exactValue (w : Fin n→ℂ) (j : J):= (-GeometryArea.hand (cells j)/4)*
      IncirclePolynomial.incircle (pos w (atSite j 0)) (pos w (atSite j 1)) (pos w (atSite j 2)) (pos w (atSite j 3))
    let width:=5*(4*B+3*exponent B (R+2) T+T+6*Nat.clog 2 (n+1)+13)+8
    (0<σ ∧ (σ:ℝ)≤min ((1/K)/400) (τ:ℝ)/(2*K*((r:ℝ)+2)^2)) ∧
    Function.Injective μ ∧ GenericPosition.general (Finset.univ.image μ) ∧
    (∀ i,(LayoutCode.enc (μ i).1).length≤width ∧ (LayoutCode.enc (μ i).2).length≤width) ∧
    (∀ᵐ w ∂Measure.pi (fun _ : Fin n=>ν), NoCollinear (pos w) ∧ StabilityGeneric.NoCocircular (pos w)) ∧
    (∀ (w : Fin n→ℂ) i,‖w i‖≤r →
       ‖X w i-complexOf (p i)‖<(σ:ℝ)*((r:ℝ)+2) ∧
       (σ:ℝ)*((r:ℝ)+2)≤(1/K)/(800*K) ∧ (1/K)/(800*K)≤1/800) ∧
    (∀ w : Fin n→ℂ, Preserves (fun i : {i : Fin n // ‖w i‖≤r}=>realPoint (p i.val))
       (fun i=>pos w i.val)) ∧
    (∀ (w : Fin n→ℂ) (j : J), (∀ i,‖w (atSite j i)‖≤r) →
       |exactValue w j/(σ:ℝ)-Λ w j|<τ ∧ ((τ:ℝ) < |Λ w j| → (0<exactValue w j ↔ 0<Λ w j))) ∧
    (Measure.pi (fun _ : Fin n=>ν)).real {w | ∃ j,|Λ w j|≤τ} ≤ 2*G*Fintype.card J*τ :=by
  intro σ K μ X pos Λ exactValue width
  have nonneg : 0≤r :=by linarith
  have nonnegR : (0:ℝ)≤r:=by exact_mod_cast nonneg
  obtain ⟨sp,small,conf,last,coarse,safe,taylor⟩:=calibration B nonneg br hτ bt
  have sq : 0<σ:=by exact_mod_cast sp
  have gen:=StabilityJitter.unit_spec (ideal p ms σ) sq hτ
  have enc:= (WidthCoordinates.polynomial_and_width p (fun i=>shift ms (p i)) baseWidth
      (fun i=>size ms (p i) (baseWidth i) fieldWidth) bt (R:=R+2)).1
  rw [StabilityJitterBits.indexed] at enc
  refine ⟨⟨sq,small⟩,gen.1,gen.2.1,(fun i=>enc _ (List.mem_ofFn.mpr ⟨i,rfl⟩)),?_,
    (fun w i ok=>⟨nonlarge p ms fields sq hτ ht.le w i ok,conf,last⟩),?_,?_,?_⟩
  · let a :=fun i=>realPoint (GenericCentres.reconstruct σ (μ i))
    have h:=Diffuse.no_collinear ν strips a sp.ne'
    have k:=Diffuse.no_cocircular ν hg strips a sp.ne'
    filter_upwards [h,k] with w hw kw
    have shape : pos w=fun i=>StabilityGeneric.point (a i) σ (w i) :=by
      funext i
      apply Prod.ext <;> simp [pos,X,observed,StabilityGeneric.point,a,μ,complexOf,realPoint]
    rw [shape]
    exact ⟨hw,kw⟩
  · exact fun w=>certificates p ms fields baseWidth sq hτ ht.le w nonnegR coarse safe
  · exact fun w j ok=>cell_error p ms fields sq hτ ht.le w _ (param j) _ (read j) ok
      ((le_div_iff₀ (by norm_num)).2 (by linarith only [taylor])) coarse
  · exact all_cells ν hg (by exact_mod_cast hτ.le) strips cells atSite four (fun i=>complexOf (shift ms (p i)))

end MostLikelyDelaunay.PlacementStability
