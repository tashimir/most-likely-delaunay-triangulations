-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.StabilityConstants

namespace MostLikelyDelaunay.LocalStability
open GridCurves CellRealization GeometryFields GeometryLabels
open GeometryFieldCost VaryingBudget VaryingPlacement VaryingNearTie
open VaryingMarks MeasureTheory Strip StabilityFaces RationalClearanceBits
open StabilityPrecision StabilityConstants
open IncircleStability (Box)

theorem local_geometric_stability {J : Type*} [Fintype J] {n B R T : ℕ}
    (p : Fin n→Point) (ms : List Mark) (cells : J→Cell) (atSite : J→Fin 4→Fin n)
    (four : ∀ j,Function.Injective (atSite j)) (read : ∀ j i,p (atSite j i)=site (cells j) i)
    (param : ∀ j,0<(cells j).t ∧ (cells j).t<1/4)
    (baseWidth : ∀ i,pointBound (p i) B) (fieldWidth : ∀ m∈ms,bounded m.2 B)
    (fields : ∀ m∈ms,|m.2|<1/2) (r τ : ℚ) (hr:1≤r) (hτ:0<τ) (ht:τ<1)
    (br:bounded r R) (bt:bounded τ T) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {G : ℝ} (hg:0≤G) (strips:BoundedStrips ν G) :
    let rs:=rStar B
    let CP:=constP B
    let σ:=scale B R T
    let μ:=VaryingPlacement.centres p ms σ τ
    let ζ:=VaryingPlacement.residual p ms σ τ
    let d (i : Fin n):=VaryingMarks.shift ms (p i)
    let X (w : Fin n→ℂ) (i : Fin n):=observed p ms σ τ w i
    let pos (w : Fin n→ℂ) (i : Fin n) := ((X w i).re,(X w i).im)
    let Λ (w : Fin n→ℂ) (j : J):=score (cells j) (PlacementStability.threshold p ms (atSite j)) (w ∘ atSite j)
    let Γ (q : Fin n→IncirclePolynomial.Point) (j : J):=(-GeometryArea.hand (cells j)/4)*
      IncirclePolynomial.incircle (q (atSite j 0)) (q (atSite j 1)) (q (atSite j 2)) (q (atSite j 3))
    let P (i : Fin n):=realPoint (p i)
    let width:=5*(4*B+3*exponent B (R+2) T+T+6*Nat.clog 2 (n+1)+13)+8
    (0<rs ∧ rs≤1 ∧ 1≤CP ∧ 1/rs=2^(100*(B+1)) ∧ CP=2^(100*(B+1))) ∧
    (∀ a b c,GridCurves.orient (p a) (p b) (p c)≠0 → rs≤|GridCurves.orient (p a) (p b) (p c)|) ∧
    (∀ a b c e,GridCurves.incircle (p a) (p b) (p c) (p e)≠0 →
      rs≤|GridCurves.incircle (p a) (p b) (p c) (p e)|) ∧
    (∀ (q : Fin n→IncirclePolynomial.Point) (u : ℝ),u≤1 →
      (∀ a b c,Box u (q a-P a) → Box u (q b-P b) → Box u (q c-P c) →
        |IncirclePolynomial.orient (q a) (q b) (q c)-GridCurves.orient (p a) (p b) (p c)|≤CP*u) ∧
      (∀ a b c e,Box u (q a-P a) → Box u (q b-P b) → Box u (q c-P c) → Box u (q e-P e) →
        |IncirclePolynomial.incircle (q a) (q b) (q c) (q e)-GridCurves.incircle (p a) (p b) (p c) (p e)|
          ≤CP*u) ∧
      (∀ j,(∀ i,Box u (q (atSite j i)-P (atSite j i))) →
        |Γ q j-Γ P j-GeometryLinear.linear (cells j) (fun i=>q (atSite j i)-P (atSite j i))|
          ≤CP*u^2)) ∧
    (σ=1/2^exponent B (R+2) T ∧ 0<σ ∧ σ≤min (rs/400) τ/(2*CP*(r+2)^2)) ∧
    (∀ i,σ • μ i=p i+σ • d i+ζ i ∧ |(ζ i).1|<σ*τ/32 ∧ |(ζ i).2|<σ*τ/32 ∧ ‖complexOf (d i)‖<1/2 ∧
      (d i=0 ∨ ∃ c f,(c,f)∈ms ∧ site c 3=p i ∧ d i=f • rayQ c 3)) ∧
    (∀ w i,X w i=(σ:ℝ) • (complexOf (μ i)+w i)) ∧
    Function.Injective μ ∧ GenericPosition.general (Finset.univ.image μ) ∧
    (∀ i,(LayoutCode.enc (μ i).1).length≤width ∧ (LayoutCode.enc (μ i).2).length≤width) ∧
    (∀ᵐ w ∂Measure.pi (fun _ : Fin n=>ν), NoCollinear (pos w) ∧ StabilityGeneric.NoCocircular (pos w)) ∧
    (∀ (w : Fin n→ℂ) i,‖w i‖≤r →
       ‖X w i-complexOf (p i)‖<(σ:ℝ)*((r:ℝ)+2) ∧
       (σ:ℝ)*((r:ℝ)+2)≤(rs:ℝ)/(800*(CP:ℝ)) ∧ (rs:ℝ)/(800*(CP:ℝ))≤1/800) ∧
    (∀ w : Fin n→ℂ, Preserves (fun i : {i : Fin n // ‖w i‖≤r}=>P i.val) (fun i=>pos w i.val)) ∧
    (∀ (w : Fin n→ℂ) (j : J), (∀ i,‖w (atSite j i)‖≤r) →
       |Γ (pos w) j/(σ:ℝ)-Λ w j|<τ ∧ ((τ:ℝ) < |Λ w j| → (0<Γ (pos w) j ↔ 0<Λ w j))) ∧
    (Measure.pi (fun _ : Fin n=>ν)).real {w | ∃ j,|Λ w j|≤τ} ≤ 2*G*Fintype.card J*τ := by
  intro rs CP σ μ ζ d X pos Λ Γ P width
  obtain ⟨-,inj,gen,enc,ae,one,-,two,three⟩:=PlacementStability.local_stability p ms cells atSite four
    read param baseWidth fieldWidth fields r τ hr hτ ht br bt ν hg strips
  obtain ⟨sp,small,conf,last,coarse,safe,-⟩:=
    VaryingBudget.calibration B (by linarith : (0:ℚ)≤r) br hτ bt
  have cr : ((rs:ℚ):ℝ)=1/(2:ℝ)^certBits B := by simp [rs,rStar]
  have cc : ((CP:ℚ):ℝ)=(2:ℝ)^certBits B := by simp [CP,constP]
  have kp : (0:ℝ)<(2:ℝ)^certBits B := by positivity
  have conf' : (σ:ℝ)*((r:ℝ)+2)≤(rs:ℝ)/(800*(CP:ℝ)) := by rw [cr,cc]; exact conf
  have last' : (rs:ℝ)/(800*(CP:ℝ))≤1/800 := by rw [cr,cc]; exact last
  have spec:=StabilityJitter.unit_spec (ideal p ms σ) (show 0<σ by exact_mod_cast sp) hτ
  obtain ⟨r0,r1,c1⟩:=range B
  obtain ⟨s0,s1,-⟩:=sizes B
  refine ⟨⟨r0,r1,c1,s0,s1⟩,?_,?_,?_,⟨rfl,by exact_mod_cast sp,?_⟩,?_,fun w i=>scaled p ms σ τ w i,
    inj,gen,enc,ae,
    fun w i h=>⟨(one w i h).1,conf',last'⟩,?_,two,three⟩
  · exact fun a b c nz=>orient_lower (baseWidth a) (baseWidth b) (baseWidth c) nz
  · exact fun a b c e nz=>incircle_lower (baseWidth a) (baseWidth b) (baseWidth c) (baseWidth e) nz
  · intro q u hu
    refine ⟨fun a b c ha hb hc=>orient_change (baseWidth a) (baseWidth b) (baseWidth c) ha hb hc hu,
      fun a b c e ha hb hc he=>incircle_change (baseWidth a) (baseWidth b) (baseWidth c) (baseWidth e)
        ha hb hc he hu,?_⟩
    intro j hj
    have base (i : Fin 4) : P (atSite j i)=realPoint (site (cells j) i) := by
      show realPoint (p (atSite j i))=_
      rw [read]
    have zero : Γ P j=0 := by
      change (-GeometryArea.hand (cells j)/4)*IncirclePolynomial.incircle (P (atSite j 0))
        (P (atSite j 1)) (P (atSite j 2)) (P (atSite j 3))=0
      rw [base,base,base,base]
      exact cell_base (cells j)
    have h:=cell_change B (cells j) (fun i=>q (atSite j i)-P (atSite j i)) hj hu
    have e (i : Fin 4) : realPoint (site (cells j) i)+(q (atSite j i)-P (atSite j i))=q (atSite j i) := by
      rw [base]
      abel
    simp only [e] at h
    rw [zero,sub_zero]
    exact h
  · have le : ((σ:ℚ):ℝ)≤((min (rs/400) τ/(2*CP*(r+2)^2):ℚ):ℝ) := by
      simp only [Rat.cast_div,Rat.cast_min,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_ofNat,cr,cc]
      exact small
    exact (Rat.cast_le (K:=ℝ)).mp le
  · intro i
    have box:=spec.2.2 i
    refine ⟨?_,?_,?_,radius ms (p i) fields,alternatives ms (p i)⟩
    · have eq : σ • μ i=GenericCentres.reconstruct σ (μ i) := by
        ext <;> simp [GenericCentres.reconstruct]
      rw [eq]
      change _=ideal p ms σ i+(GenericCentres.reconstruct σ (μ i)-ideal p ms σ i)
      abel
    · exact box.1
    · exact box.2
  · intro w
    have gap : (CP:ℝ)*((σ:ℝ)*((r:ℝ)+2))<rs := by
      rw [cr,cc,lt_div_iff₀ kp]
      calc (2:ℝ)^certBits B*((σ:ℝ)*((r:ℝ)+2))*(2:ℝ)^certBits B
          =((2:ℝ)^certBits B)^2*((σ:ℝ)*((r:ℝ)+2)) := by ring
        _ < 1 := safe
    apply preserved (p:=fun i : {i : Fin n // ‖w i‖≤r}=>p i.val) (fun i=>baseWidth i.val) _ coarse gap
    intro i
    have h:=(one w i.val i.property).1
    exact ⟨(Complex.abs_re_le_norm _).trans h.le,(Complex.abs_im_le_norm _).trans h.le⟩

end MostLikelyDelaunay.LocalStability
