-- Supports "How misleading can the centres be?" in the paper.
import MostLikelyDelaunay.RankEndpoint

namespace MostLikelyDelaunay.RankSample
open MeasureTheory ProbabilityTheory LineDensity Reduction TieWitness RationalMode

theorem observed_bound {n N : ℕ} (a : Vector (n+n)) (T centre : Faces n) (ne : centre≠T)
    (rule : (Fin N→Vector (n+n))→Faces n)
    (allowed : ∀ x, rule x=centre ∨ ∃ i,TypeClassifier.classify (sites (x i))=some (rule x)) :
    let μ:=Measure.pi (fun _ : Fin N=>joint a 1)
    μ.real {x | rule x=T}≤1-(1-prob a T)^N ∧ 1-(1-prob a T)^N≤N*prob a T :=by
  let ν:=joint a 1
  let μ:=Measure.pi (fun _ : Fin N=>ν)
  let _ : IsProbabilityMeasure ν :=inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let E:=event T
  have meas : MeasurableSet E :=measurable_event T
  let any : Set (Fin N→Vector (n+n)) := ⋃ i : Fin N,Function.eval i ⁻¹' E
  have misses : anyᶜ=Set.univ.pi (fun _ : Fin N=>Eᶜ) :=by
    ext x
    simp [any,Set.mem_pi]
  have anyMeas:MeasurableSet any:=MeasurableSet.iUnion fun i=>meas.preimage (measurable_pi_apply i)
  have all : μ.real any =1-(1-prob a T)^N :=by
    have complement:=probReal_compl_eq_one_sub (μ:=μ) anyMeas
    rw [misses] at complement
    have product:μ.real (Set.univ.pi (fun _ : Fin N=>Eᶜ)) = (ν.real Eᶜ)^N :=by
      dsimp only [μ]
      rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
      simp [measureReal_def]
    rw [product,probReal_compl_eq_one_sub meas] at complement
    change (1-prob a T)^N=1-μ.real any at complement
    linarith
  change μ.real {x | rule x=T}≤_ ∧ _
  rw [←all]
  constructor
  · apply measureReal_mono (fun x success=>?_)
    rcases allowed x with cen|⟨i,h⟩
    · exact False.elim (ne (cen.symm.trans success))
    · exact Set.mem_iUnion.mpr ⟨i,h.trans (congrArg some success)⟩
  · have one (i : Fin N) : μ.real (Function.eval i ⁻¹' E)=prob a T :=
      congrArg ENNReal.toReal ((measurePreserving_eval (fun _ : Fin N=>ν) i).measure_preimage meas.nullMeasurableSet)
    apply (measureReal_iUnion_fintype_le _).trans
    simp [one]

theorem factorial_ceiling {n N : ℕ} (a : Vector (n+n)) (T centre : Faces n) (ne : centre≠T)
    (rule : (Fin N→Vector (n+n))→Faces n)
    (allowed : ∀ x,rule x=centre ∨ ∃ i,TypeClassifier.classify (sites (x i))=some (rule x))
    (np : 0<N) (rare : prob a T<3/((n-1).factorial:ℝ)) :
    (Measure.pi (fun _ : Fin N=>joint a 1)).real {x | rule x=T} < 3*N/((n-1).factorial:ℝ) :=by
  obtain ⟨hit,union⟩:=observed_bound a T centre ne rule allowed
  apply (hit.trans union).trans_lt
  have more:=mul_lt_mul_of_pos_left rare (show (0:ℝ)<N by exact_mod_cast np)
  calc _ < _ :=more
       _ = _ :=by ring

end MostLikelyDelaunay.RankSample
