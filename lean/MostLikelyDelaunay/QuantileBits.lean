-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.QuantilePlane
import MostLikelyDelaunay.FairCoins
import Mathlib.Algebra.BigOperators.Fin

namespace MostLikelyDelaunay.QuantileBits
open MeasureTheory FairCoins
open scoped BigOperators

def strands (m k : ℕ) : Tape (m*k) ≃ (Fin m→Tape k) where
  toFun w i j := w (finProdFinEquiv (i,j))
  invFun v z := v (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
  left_inv w := by funext z; exact congrArg w (finProdFinEquiv.apply_symm_apply z)
  right_inv v := by funext i j; simp

def numeral (k : ℕ) : Tape k ≃ Fin (2^k) :=
  ((Equiv.refl (Fin k)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

def indices (m k : ℕ) : Tape (m*k) ≃ (Fin m→Fin (2^k)) :=
  (strands m k).trans ((Equiv.refl (Fin m)).arrowCongr (numeral k))

def classify {m k : ℕ} {T : Type*} (rep : Fin (2^k)→ℝ) (out : (Fin m→ℝ)→T)
    (w : Tape (m*k)) : T := out (fun i=>rep (indices m k w i))

theorem one_trial {m k : ℕ} {T : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (bin : ℝ→Fin (2^k)) (hb : Measurable bin)
    (uniform : ∀ j,μ.real (bin ⁻¹' {j})=1/((2^k:ℕ):ℝ))
    (rep : Fin (2^k)→ℝ) (out : (Fin m→ℝ)→T) (t : T) :
    (Measure.pi (fun _ : Fin m=>μ)).real {x | out (fun i=>rep (bin (x i)))=t} =
      (count (fun w=>classify rep out w=t):ℝ)/(2:ℝ)^(m*k) := by
  classical
  let e:=indices m k
  let s (x : Fin m→ℝ) : Tape (m*k) := e.symm (fun i=>bin (x i))
  let A:Finset (Tape (m*k)):=Finset.univ.filter (fun w=>classify rep out w=t)
  have fibre (w : Tape (m*k)) : s ⁻¹' {w}=Set.univ.pi (fun i=>bin ⁻¹' {e w i}) := by
    ext x
    change e.symm (fun i=>bin (x i))=w ↔ ∀ i∈Set.univ,bin (x i)=e w i
    rw [Equiv.symm_apply_eq]
    simp only [Set.mem_univ,true_implies,funext_iff]
  have measurableFibre (w : Tape (m*k)) : MeasurableSet (s ⁻¹' {w}) := by
    rw [fibre]
    exact MeasurableSet.univ_pi (fun i=>hb (measurableSet_singleton _))
  have mass (w : Tape (m*k)) : (Measure.pi (fun _ : Fin m=>μ)).real (s ⁻¹' {w})=1/(2:ℝ)^(m*k) := by
    rw [fibre,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
    simp only [←measureReal_def,uniform,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow,←pow_mul,Nat.mul_comm k m]
  have event : {x : Fin m→ℝ | out (fun i=>rep (bin (x i)))=t}=s ⁻¹' (↑A:Set (Tape (m*k))) := by
    ext x
    change _ ↔ s x ∈ Finset.univ.filter (fun w=>classify rep out w=t)
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    simp [s,e,classify]
  rw [event,←sum_measureReal_preimage_singleton A (fun w _=>measurableFibre w)]
  simp only [mass,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
  rfl

end MostLikelyDelaunay.QuantileBits
