-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.SamplingSelection

namespace MostLikelyDelaunay.DifferencesLaw
open SamplingMoments MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {T : Type*} [Fintype T]

open Classical in
private theorem expand {n : ℕ} (h : List T→ℝ) (y : Fin n→T) :
    h (List.ofFn y)=∑ x : Fin n→T,h (List.ofFn x)*(if List.ofFn y=List.ofFn x then 1 else 0) := by
  classical
  simp [List.ofFn_inj,mul_ite]

theorem product_expectation (p : T→ℝ) (hp : ∀ a,0≤p a) (total : ∑ a,p a=1)
    (n : ℕ) (h : List T→ℝ) :
    expect p n h=∑ x : Fin n→T,h (List.ofFn x)*(∏ i,p (x i)) := by
  classical
  let terms (x : Fin n→T) (xs : List T) := h (List.ofFn x)*(if xs=List.ofFn x then 1 else 0)
  have split (xs : List T) (len : xs.length=n) : h xs=∑ x,terms x xs := by
    subst n
    simpa [terms] using expand h xs.get
  have decompose : expect p n h=expect p n (fun xs=>∑ x,terms x xs) :=
    le_antisymm (expect_mono p hp n _ _ fun xs len=>(split xs len).le)
      (expect_mono p hp n _ _ fun xs len=>(split xs len).symm.le)
  rw [decompose,expect_sum]
  apply Finset.sum_congr rfl
  intro x _
  have atom:=SamplingSelection.probability_of_word p total (List.ofFn x)
  rw [List.length_ofFn,List.map_ofFn,Fin.prod_ofFn] at atom
  dsimp only [terms]
  rw [expect_scale,atom]
  rfl

theorem event {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (X : Fin n→Ω→T)
    (hm : ∀ i, Measurable (X i)) (ind : iIndepFun X μ) (p : T→ℝ)
    (law : ∀ i a,μ.real ((X i) ⁻¹' {a})=p a) (hp : ∀ a,0≤p a) (total : ∑ a,p a=1)
    (A : List T→Prop) [DecidablePred A] :
    μ.real {ω | A (List.ofFn (fun i=>X i ω))} = expect p n (fun xs=>if A xs then 1 else 0) := by
  rw [product_expectation p hp total]
  rw [HistogramRecovery.event_probability μ X hm ind p law (fun x=>A (List.ofFn x))]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

end MostLikelyDelaunay.DifferencesLaw
