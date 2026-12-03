-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.NativePipeline

namespace MostLikelyDelaunay.CellHalting
open WordMachine TMCall TMTable TMProgram TMCompile
open TMStep Driver Registers SimulatorPipeline FaceCost

def routine (p : Machine) := seq (Bootstrap.boot 11) (program (code p))
def polynomial (p : Machine) := budget (allStates p) 13 (loading 11) (runtime p)

theorem transition_run (p : Machine) (x r : Word) :
    ∃ (steps : ℕ) (last : Config (routine p).s),
      steps≤(polynomial p).atN (x.length+r.length) ∧
      Runs (routine p).control steps (start (compile (routine p).control 0) x r) last ∧
      (routine p).control (key last)=none ∧ last.outRev.reverse=(execute p x r).val := by
  let m:=x.length+r.length
  let first:=Driver.first (allStates p) 11 x r
  obtain ⟨t,ht,boot⟩:=Driver.start_ok (allStates p) 11 x r
  obtain ⟨n,z,hn,path,halt,answer⟩:=pipeline_ok p x r
  rw [first_eq] at path
  have hrun : n≤(runtime p).atN m := by
    simpa only [runtime,P.atN,powP_at,CoinsFuel.spentP_eval,m] using hn
  obtain ⟨u,hu,run⟩:=program_ok (code p) path halt
  have room : regBits first+n+1≤(loading 11).atN m+(runtime p).atN m+1 := by
    change t+regBits first≤(loading 11).atN m at ht;omega
  have time : u≤(work (allStates p) 13 (1+2*13)+2)*((loading 11).atN m+(runtime p).atN m+1)^2 :=
    (hu.trans (quadratic _ _ _ _)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room 2))
  have bound : t+(u+1)≤(polynomial p).atN m := by
    change t+regBits first≤(loading 11).atN m at ht
    simp only [polynomial,budget,P.atN,powP_at];omega
  let startConfig:=start (compile (routine p).control 0) x r
  have matched : tapeMatch startConfig ⟨x,r,[],[]⟩ :=
    ⟨StackTape.load_rep _,StackTape.load_rep _,StackTape.load_rep _,rfl⟩
  obtain ⟨state,h,final,shape⟩:=(boot.seq run) startConfig rfl matched
  exact ⟨_,state,bound,h,final,(congrArg List.reverse shape.2.2.2).trans answer⟩

theorem polynomial_steps (p : Machine) :
    ∃ C d : ℕ,∀ x r : Word,∃ (n : ℕ) (last : Config (routine p).s),
      n≤C*(x.length+r.length+1)^d ∧
      Runs (routine p).control n (start (compile (routine p).control 0) x r) last ∧
      (routine p).control (key last)=none ∧ last.outRev.reverse=(execute p x r).val := by
  obtain ⟨C,d,cap⟩:=(polynomial p).power
  refine ⟨C,d,?_⟩
  intro x r
  obtain ⟨n,z,h,rest⟩:=transition_run p x r
  exact ⟨n,z,h.trans (cap _),rest⟩

end MostLikelyDelaunay.CellHalting
