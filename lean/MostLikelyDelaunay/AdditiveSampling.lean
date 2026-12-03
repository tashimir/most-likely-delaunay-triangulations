-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.SamplingMachine
import MostLikelyDelaunay.Execution
import MostLikelyDelaunay.InputBits

namespace MostLikelyDelaunay.AdditiveSampling
open LayoutCode

def encodeInput : Execution.InputEncoding :=
  fun {_} c v ε δ=>enc (SamplingMachine.input c v ε δ)

theorem public_budget {s : ℕ} (c : Planar.Centres s) (v : Planar.Columns s)
    (ε δ : ℚ) :
    let a:=SamplingMachine.input c v ε δ
    SamplingLimits.measure (s+1) (enc a).length ε δ ≤
      65*(InputBits.binaryLength a+⌈1/ε⌉₊+SampleSize.confidence δ+1) := by
  dsimp only
  unfold SamplingLimits.measure
  let a:=SamplingMachine.input c v ε δ
  have bound:=InputBits.encoded_le a
  have n:=InputBits.sites_le a
  rw [show a.1.length=s+1 from List.length_ofFn] at n
  change s+1+(enc a).length+⌈1/ε⌉₊+SampleSize.confidence δ+1 ≤
    65*(InputBits.binaryLength a+⌈1/ε⌉₊+SampleSize.confidence δ+1)
  omega

theorem additive_sampling_guarantee : Execution.Specification SamplingMachine.machine (@encodeInput) :=
  Execution.of_exact SamplingMachine.machine (@encodeInput) (@SamplingMachine.exact_run)

end MostLikelyDelaunay.AdditiveSampling
