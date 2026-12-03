-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.SamplerSeries
import MostLikelyDelaunay.NormalSampler
import MostLikelyDelaunay.CellCandidates

namespace MostLikelyDelaunay.SamplerEvaluator
open LayoutCode RationalMachine SamplerLoop SamplerSeries
open NormalScale NormalQuantiles
open TaylorBounds (degree)

def sizeU : Op ℕ ℕ :=
  let c := (MarkAxis.binary.comp DigitList.unpack).comp length
  ⟨Nat.size,c.tm,fun n=>by rw [c.run];exact congrArg enc (Nat.size_eq_bits_len n)⟩

def cut : Op ℕ ℕ := sizeU.add (konst 2)
def normB : Op ℕ ℕ := sizeU.add (konst 6)
def levels : Op ℕ ℕ := (sizeU.add sizeU).add (konst 6)

theorem levels_val (q : ℕ) : levels.val q=NormalQuantiles.depth q := by
  change q.size+q.size+6=2*q.size+6
  omega

def termsCount : Op ℕ ℕ :=
  let b:=normB
  let square:=(b.pair b).comp CellCandidates.mulU
  (((square.add square).add b).add b).add (konst 8)

theorem count_val (q : ℕ) : termsCount.val q=degree (NormalScale.normBound q)+1 := by
  let b := (q.size+6)
  change b*b+b*b+b+b+8=2*b^2+2*b+7+1
  ring

def cdf : Op (ℕ×ℚ) ℚ :=
  let n:=fst.comp termsCount
  let a:=(snd.pair n).comp sums
  let b:=(((fst.comp normB).comp rational).pair n).comp sums
  add (konst (1/2)) (divQ a (mul (konst 2) b))

theorem cdf_ok (q : ℕ) (r : ℚ) : cdf.val (q,r)=NormalSampler.evaluator q r := by
  change 1/2+partialSum r (termsCount.val q)/(2*partialSum ((NormalScale.normBound q:ℕ):ℚ) (termsCount.val q))=_
  rw [count_val]
  rfl

end MostLikelyDelaunay.SamplerEvaluator
