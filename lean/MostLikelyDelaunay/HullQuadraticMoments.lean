-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullCubature
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

namespace MostLikelyDelaunay.HullQuadraticMoments
open MeasureTheory Finset HullCubature
open scoped BigOperators
abbrev Poly := MvPolynomial (Fin 5) ℚ
abbrev Index := Fin 5 →₀ ℕ

noncomputable def ev (p : Poly) (r : ℝ) (x : Fin 4→ℝ) : ℝ :=
  p.eval₂ (Rat.castHom ℝ) (Fin.cons r x)

def term (p : Poly) (e : Index) : Term := (fun i=>e i.succ,p.coeff e)

def evenPart (D : ℚ) (p : Poly) (e : Index) : ℚ :=
  if e 0 % 2 = 0 then moment (term p e)*D^(e 0/2) else 0

def oddPart (D : ℚ) (p : Poly) (e : Index) : ℚ :=
  if e 0 % 2 = 1 then moment (term p e)*D^(e 0/2) else 0

noncomputable def reduce (D : ℚ) (p : Poly) : ℚ×ℚ :=
  (∑ e∈p.support,evenPart D p e,∑ e∈p.support,oddPart D p e)

private theorem int_term (t : Term) : (∫ x,monomial t x ∂box)=(moment t:ℝ) := by
  simpa [evaluate,moments] using integral_exact [t]

private theorem integrable_term (t : Term) : Integrable (monomial t) box := by
  let : IsProbabilityMeasure coordinate := ⟨by simp [coordinate,Real.volume_Icc]⟩
  apply Integrable.const_mul
  exact Integrable.fintype_prod (fun i=>show IntegrableOn (fun x : ℝ=>x^(t.1 i)) (Set.Icc 0 1) volume from
    (continuous_id.pow _).continuousOn.integrableOn_compact isCompact_Icc)

private theorem decompose (p : Poly) (r : ℝ) (x : Fin 4→ℝ) :
    ev p r x=∑ e∈p.support,r^(e 0)*monomial (term p e) x := by
  rw [ev,MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro e _
  rw [Fin.prod_univ_succ]
  simp [monomial,term];ring

private theorem split_power (D : ℚ) {r : ℝ} (hr : r^2=(D:ℝ)) (p : Poly) (e : Index) :
    r^(e 0)*(moment (term p e):ℝ)=(evenPart D p e:ℝ)+r*(oddPart D p e:ℝ) := by
  let k:=e 0
  have key : r^(e 0)=((D:ℝ)^(k/2))*r^(k%2) := by
    calc r^(e 0) = r ^(2*(k/2)+k%2) := by dsimp [k];congr 1;omega
         _ = _ := by rw [pow_add,pow_mul,hr]
  rw [key]
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · change e 0%2=0 at h
    simp [evenPart,oddPart,k,h]
    ring
  · change e 0%2=1 at h
    simp [evenPart,oddPart,k,h]
    ring

theorem integral_reduced (p : Poly) (D : ℚ) {r : ℝ} (hr : r^2=(D:ℝ)) :
    (∫ x,ev p r x ∂box)=((reduce D p).1:ℝ)+r*((reduce D p).2:ℝ) := by
  simp_rw [decompose]
  rw [integral_finsetSum _ (fun e _=>(integrable_term (term p e)).const_mul _)]
  simp_rw [integral_const_mul,int_term,split_power D hr p]
  simp [reduce,Finset.sum_add_distrib,Finset.mul_sum]

theorem table_size (p : Poly) : p.support.card≤(p.totalDegree+1)^5 := by
  let code : (e : p.support) → (Fin 5 → Fin (p.totalDegree+1)) := fun e i =>
    ⟨e.val i,Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support i e.property).trans
        (MvPolynomial.degreeOf_le_totalDegree p i))⟩
  have inj : Function.Injective code := by
    intro a b hab; apply Subtype.ext; ext i
    exact congrArg Fin.val (congrFun hab i)
  simpa using Fintype.card_le_of_injective code inj

end MostLikelyDelaunay.HullQuadraticMoments
