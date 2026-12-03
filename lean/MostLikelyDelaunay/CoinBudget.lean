-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.SamplingSchedule
import MostLikelyDelaunay.CellHalting

namespace MostLikelyDelaunay.CoinBudget
open LayoutCode Sites WordMachine Planar SampleSize

def request : Op Data BinaryOps.N := ((fst.comp length).pair snd).comp SamplingBudget.budget

theorem exact {s : ℕ} (c : Centres s) (v : Columns s) {ε δ : ℚ} (he : 0<ε) (hd : 0<δ) :
    (request.val (SamplingSchedule.input c v ε δ)).n=draws ε δ*(SeedDim s*indexBits (s+1) ε) := by
  change (SamplingBudget.budget.val ((sites c v).length,ε,δ)).n=_
  rw [SamplingBudget.budget_val _ he hd,show (sites c v).length=s+1 from List.length_ofFn,SamplingSchedule.bits_eq]

theorem preflight :
    ∃ C d : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) {ε δ : ℚ}, 0<ε → 0<δ →
    let x:=enc (SamplingSchedule.input c v ε δ)
    let R:=CellHalting.routine request.tm
    ∃ steps last,steps≤C*(x.length+1)^d ∧
      TMTable.Runs R.control steps (start (TMTable.compile R.control 0) x []) last ∧
      R.control (TMTable.key last)=none ∧ last.outRev.reverse=
        (draws ε δ*(SeedDim s*indexBits (s+1) ε)).bits := by
  obtain ⟨C,d,run⟩:=CellHalting.polynomial_steps request.tm
  refine ⟨C,d,?_⟩
  intro s c v ε δ he hd
  obtain ⟨t,z,h,tr,halt,ans⟩:=run (enc (SamplingSchedule.input c v ε δ)) []
  rw [request.run] at ans
  change z.outRev.reverse=(request.val _).n.bits at ans
  rw [exact c v he hd] at ans
  exact ⟨t,z,by simpa using h,tr,halt,ans⟩

end MostLikelyDelaunay.CoinBudget
