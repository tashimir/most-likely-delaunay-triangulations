-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.Concentration
import MostLikelyDelaunay.CoinSampling
import MostLikelyDelaunay.QuantileBits

namespace MostLikelyDelaunay.SamplingSuccess
open MeasureTheory QuantileBits SampleSize FairCoins

open Classical in

theorem additive_trials {d n : ℕ} (coords : d+1=2*n) {T : Type*} [Fintype T] [DecidableEq T]
    [MeasurableSpace (Option T)] [MeasurableSingletonClass (Option T)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (out : (Fin (d+1)→ℝ)→Option T) (mout : Measurable out)
    {ε δ : ℚ} (he : 0<ε) (hd : 0<δ) (small : δ<1)
    (bin : ℝ→Fin (bins n ε)) (hb : Measurable bin) (mono : Monotone bin)
    (rep : Fin (bins n ε)→ℚ) (inside : ∀ j,bin (rep j)=j)
    (uniform : ∀ j,μ.real (bin ⁻¹' {j})=1/(bins n ε:ℝ))
    (slices : ∀ i y, ∃ s : QuantilePlane.Slice n,QuantilePlane.Reads s
      (fun u => out (QuantileProduct.insert i u y)))
    (fallback target : T) :
    let b:=(d+1)*indexBits n ε
    let N:=draws ε δ
    let trueProb (t : T):=(Measure.pi (fun _ : Fin (d+1)=>μ)).real (out ⁻¹' {some t})
    let f:=classify (k:=indexBits n ε) (fun j=>(rep j:ℝ)) out
    1-(δ:ℝ)/2 ≤ (count (fun w : Tape (N*b) => trueProb target-(ε:ℝ) ≤
      trueProb (EmpiricalSelection.validMode (CoinSampling.draws N f w) fallback)):ℝ)/2^(N*b) := by
  classical
  dsimp only
  let f:=classify (k:=indexBits n ε) (fun j=>(rep j:ℝ)) out
  let p:=CoinSampling.law f
  let prob (t : T) := (Measure.pi (fun _ : Fin (d+1)=>μ)).real (out ⁻¹' {some t})
  have hr : Measurable ((fun j=>(rep j:ℝ)) ∘ bin) := (measurable_of_finite _).comp hb
  have rounding (t : T) : |prob t-p (some t)| ≤ (ε:ℝ)/4 := by
    have h:=QuantilePlane.output_bound coords μ out mout bin mono (fun j=>(rep j:ℝ)) inside hr
      (fun j=>(uniform j).le) slices {some t}
    dsimp only at h
    have matchLaw:=one_trial (k:=indexBits n ε) μ bin hb uniform (fun j=>(rep j:ℝ)) out (some t)
    change _ = p (some t) at matchLaw
    exact (show |prob t-p (some t)|≤(n:ℝ)^4/(bins n ε:ℝ) by rw [←matchLaw];exact h).trans (rounding_budget n he)
  have sel:=Concentration.additive_success p (CoinSampling.law_nonneg f)
    (CoinSampling.law_total f) prob fallback target he hd small rounding
  let A (xs : List (Option T)) := prob target-(ε:ℝ) ≤ prob (EmpiricalSelection.validMode xs fallback)
  exact sel.trans_eq (CoinSampling.trials (draws ε δ) f A).symm

end MostLikelyDelaunay.SamplingSuccess
