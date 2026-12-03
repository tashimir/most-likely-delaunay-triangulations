-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Sites
import MostLikelyDelaunay.SamplingLimits
import MostLikelyDelaunay.BinarySearch

namespace MostLikelyDelaunay.SamplingSchedule
open LayoutCode Sites SamplingLimits SamplingBudget Planar SampleSize

abbrev E := (List Site × ℕ × ℕ) × ℕ × ℕ
abbrev Args := Data × List Bool

def plan : Op Args E :=
  let ps:=fst.L
  let n:=ps.comp length
  let b:=snd.comp length
  let k:=(n.pair fst.R.L).comp index
  let q:=((k.comp BinarySearch.power).pair ((n.pair b).comp capOp)).comp bounded
  let rows:=((fst.R.comp drawBin).pair b).comp bounded
  let width:=((n.add n).pair k).comp LatticeNormalize.mulU
  (ps.pair (k.pair q)).pair (rows.pair width)

def input {s : ℕ} (c : Centres s) (v : Columns s) (ε δ : ℚ) : Data := (sites c v,ε,δ)

theorem bits_eq (s : ℕ) (ε δ : ℚ) :
    bits (s+1) ε δ=draws ε δ*(SeedDim s*indexBits (s+1) ε) := by
  have e:(s+1)+(s+1)=SeedDim s := by unfold SeedDim;omega
  simp only [bits,e]

theorem plan_val {s : ℕ} (c : Centres s) (v : Columns s)
    {ε δ : ℚ} (he:0<ε) (het:ε≤1) (hd:0<δ) (hdt:δ<1)
    (w : FairCoins.Tape (draws ε δ*(SeedDim s*indexBits (s+1) ε))) :
    plan.val (input c v ε δ,List.ofFn w)=
    ((sites c v,indexBits (s+1) ε,bins (s+1) ε),draws ε δ,SeedDim s*indexBits (s+1) ε) := by
  let p:=sites c v
  let b:=(List.ofFn w).length
  have n:p.length=s+1 := List.length_ofFn
  have bw:b=bits (s+1) ε δ := List.length_ofFn.trans (bits_eq s ε δ).symm
  change ((p,index.val (p.length,ε), bounded.val (⟨2^(index.val (p.length,ε))⟩,capOp.val (p.length,b))),
    bounded.val (drawBin.val (ε,δ),b),(p.length+p.length)*index.val (p.length,ε))=_
  rw [n,bw,index_val _ he,cap_val,bounded_val,bounded_val,draw_val he hd]
  change ((p,indexBits (s+1) ε,min _ (bins (s+1) ε)),min _ (draws ε δ),_)=_
  rw [Nat.min_eq_right (fits_bins (by omega) he het hd hdt),
    Nat.min_eq_right (fits_draws (δ:=δ) (by omega) he het)]
  have e:(s+1)+(s+1)=SeedDim s := by unfold SeedDim;omega
  rw [e]

end MostLikelyDelaunay.SamplingSchedule
