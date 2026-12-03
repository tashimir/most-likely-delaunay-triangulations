-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Sites
import MostLikelyDelaunay.BlockWindow
import MostLikelyDelaunay.Bits
import MostLikelyDelaunay.Sampler
import MostLikelyDelaunay.Faces

namespace MostLikelyDelaunay.Trial
open LayoutCode Planar SampleSize Sites SamplingBudget

def scalar : Op (ℕ×List Bool) ℚ :=
  let j:=((snd.comp Bits.read).pair fst).comp bounded
  (fst.pair j).comp Sampler.representative

theorem scalar_val {k : ℕ} (w : FairCoins.Tape k) :
    scalar.val (2^k,List.ofFn w)=GaussianBins.rep (2^k) (QuantileBits.numeral k w) := by
  change Sampler.representative.val (2^k,bounded.val (Bits.read.val (List.ofFn w),2^k))=_
  rw [Sampler.correct,bounded_val,Bits.read_exact]
  rw [Nat.min_eq_right (QuantileBits.numeral k w).isLt.le]
  rfl

abbrev E := List Site × ℕ × ℕ
abbrev Key := List (ℕ×ℕ×ℕ)

def trial : Op (E × List Bool) (Option Key) :=
  let n:=fst.L.comp length
  let blocks:=(((n.add n).pair fst.R.L).pair snd).comp BlockWindow.chunks
  let scalars:=(fst.R.R.pair blocks).comp scalar.mapE
  ((fst.L.pair scalars).comp locations).comp Faces.classifier

theorem trial_val {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ)
    (w : FairCoins.Tape (SeedDim s*indexBits (s+1) ε)) :
    trial.val ((sites c v,indexBits (s+1) ε,bins (s+1) ε),List.ofFn w)=
      (rounded c v ε w).map (Faces.code (s+1)) := by
  let k:=indexBits (s+1) ε

  have len : (sites c v).length+(sites c v).length=SeedDim s := by
    simp only [sites,List.length_ofFn,SeedDim];omega
  simp only [trial,Op.L,Op.R,Op.comp,Op.mapE,Op.pair,Op.add,fst,snd,length]
  rw [len,BlockWindow.chunks_exact,List.map_ofFn]
  let x:=fun i=>GaussianBins.rep (2^k) (QuantileBits.indices (SeedDim s) k w i)
  have ex : (fun i=>scalar.val (2^k,List.ofFn (CoinSampling.blocks (SeedDim s) k w i)))=x := by
    funext i
    exact scalar_val _
  simp only [Function.comp_def,bins]
  rw [ex,locations_val,Faces.ok]
  rfl

end MostLikelyDelaunay.Trial
