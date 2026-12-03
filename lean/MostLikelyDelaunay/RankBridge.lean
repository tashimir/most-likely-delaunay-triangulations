-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankParabola
import MostLikelyDelaunay.RankPerturb

namespace MostLikelyDelaunay.RankBridge
open MeasureTheory ProbabilityTheory LineDensity RankLaw RankTypes Reduction

def split {n : ℕ} (x : Vector (n+n)) : Arrays n :=
  (fun i=>x (Fin.castAdd n i),fun i=>x (Fin.natAdd n i))

theorem preserving (n : ℕ) :
    MeasurePreserving (split (n:=n)) (law (n+n)) ((law n).prod (law n)) :=by
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) :=finSumFinEquiv
  let a:=MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n=>ℝ) e.symm
  let b:=MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n=>ℝ)
  have ha:MeasurePreserving a (law (n+n)) (Measure.pi (fun _ : Fin n ⊕ Fin n=>gaussianReal 0 1)):=
    measurePreserving_piCongrLeft (α:=fun _ : Fin n ⊕ Fin n=>ℝ) (fun _=>gaussianReal 0 1) e.symm
  have hb:MeasurePreserving b (Measure.pi (fun _ : Fin n ⊕ Fin n=>gaussianReal 0 1))
      ((law n).prod (law n)):=measurePreserving_sumPiEquivProdPi (fun _=>gaussianReal 0 1)
  have eqn:split (n:=n)=b ∘ a :=by
    funext x
    have get (i : Fin n ⊕ Fin n) : a x i=x (e i) :=by
      simpa [a] using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin n ⊕ Fin n=>ℝ) e.symm x (e i)
    apply Prod.ext
    · funext i
      exact (get (Sum.inl i)).symm
    · funext i
      exact (get (Sum.inr i)).symm
  rw [eqn]
  exact hb.comp ha

theorem prob_zero {n : ℕ} (F : Faces n) :
    RationalMode.prob 0 F=RankTypes.prob F :=by
  change (law (n+n)).real (split ⁻¹' RankTypes.event F)=_
  exact congrArg ENNReal.toReal ((preserving n).measure_preimage (RankTypes.measurable_event F).nullMeasurableSet)

end MostLikelyDelaunay.RankBridge
