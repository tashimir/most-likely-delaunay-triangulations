-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Compose
import MostLikelyDelaunay.SeedProgram
import MostLikelyDelaunay.CoinAllowance

namespace MostLikelyDelaunay.NativeRandomized
open WordMachine WordKernel ClassesNative

theorem pullback_exact (f : Machine) (i : WordCode) :
    ∃ q : WordCode,SameTrials ((wordKernel i).pullback (wordMap f)) (wordKernel q) := by
  let k:=(wordKernel i).pullback (wordMap f)
  obtain ⟨b,enough⟩:=CoinAllowance.coin_majorant k
  let caller:=Compose.machine f (SeedProgram.machine i.machine i.clock)
  refine ⟨⟨caller,b⟩,CoinAllowance.same_trials k _ enough ?_⟩
  intro x r length
  have le:k.bits x≤r.length:=(enough x).trans_eq length.symm
  let t:FairCoins.Tape r.length:=fun j=>r[j]
  have eq:List.ofFn t=r:=by apply List.ext_getElem <;> simp [t]
  have take:=CoinAllowance.firstBits_word le t
  rw [eq] at take
  change (execute caller x r).val.headD false=CoinAllowance.usePrefix k x r
  rw [show caller=Compose.machine f (SeedProgram.machine i.machine i.clock) from rfl,
    Compose.exact_result,SeedProgram.run_solver]
  unfold CoinAllowance.usePrefix
  rw [dite_eq_left le]
  change _=(execute i.machine (execute f x []).val (List.ofFn (CoinAllowance.firstBits le t))).val.headD false
  rw [take]
  rfl

end MostLikelyDelaunay.NativeRandomized
