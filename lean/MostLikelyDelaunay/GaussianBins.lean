-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.SamplingSuccess
import MostLikelyDelaunay.NormalBins
import MostLikelyDelaunay.NormalSampler

namespace MostLikelyDelaunay.GaussianBins
open MeasureTheory ProbabilityTheory SampleSize QuantileBits FairCoins

def rep (q : ℕ) (j : Fin q) : ℚ := NormalSampler.abscissa q j

noncomputable def probability {m : ℕ} {T : Type*} (out : (Fin m→ℝ)→Option T) (t : T) :=
  (Measure.pi (fun _ : Fin m=>gaussianReal 0 1)).real (out ⁻¹' {some t})

noncomputable def sample {d n : ℕ} {T : Type*} [DecidableEq T] (ε δ : ℚ)
    (out : (Fin (d+1)→ℝ)→Option T) (fallback : T)
    (w : Tape (draws ε δ*((d+1)*indexBits n ε))) : T :=
  EmpiricalSelection.validMode (CoinSampling.draws (draws ε δ)
    (classify (k:=indexBits n ε) (fun j=>(rep (bins n ε) j:ℝ)) out) w) fallback

theorem guarantee {d n : ℕ} (coords : d+1=2*n) {T : Type*} [Fintype T] [DecidableEq T]
    [MeasurableSpace (Option T)] [MeasurableSingletonClass (Option T)]
    (out : (Fin (d+1)→ℝ)→Option T) (mout : Measurable out)
    (slices : ∀ i y, ∃ s : QuantilePlane.Slice n,QuantilePlane.Reads s
      (fun u => out (QuantileProduct.insert i u y)))
    {ε δ : ℚ} (he : 0<ε) (hd : 0<δ) (small : δ<1) (fallback target : T) :
    let N:=draws ε δ
    let b:=(d+1)*indexBits n ε
    1-(δ:ℝ)/2 ≤ (count (fun w : Tape (N*b) => probability out target-(ε:ℝ)≤
      probability out (sample (n:=n) ε δ out fallback w)):ℝ)/2^(N*b) := by
  let q:=bins n ε
  have pos : 0<q := Nat.two_pow_pos _
  have inside (j : Fin q) : NormalBins.bin q pos (rep q j)=j := by
    by_cases enough : 2≤q
    · obtain ⟨lo,hi⟩:=NormalSampler.in_bin enough j
      exact NormalBins.interior q pos j lo hi
    · apply Fin.ext
      have left := (NormalBins.bin q pos (rep q j)).isLt
      have right := j.isLt
      omega
  exact SamplingSuccess.additive_trials coords (gaussianReal 0 1) out mout he hd small
    (NormalBins.bin q pos) (NormalBins.measurable q pos) (NormalBins.mono q pos)
    (rep q) inside (NormalBins.uniform q pos) slices fallback target

end MostLikelyDelaunay.GaussianBins
