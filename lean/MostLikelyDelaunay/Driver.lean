-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Bootstrap
import MostLikelyDelaunay.TMCompile
import MostLikelyDelaunay.RandomizedBridge

namespace MostLikelyDelaunay.Driver
open WordMachine Registers TMTable TMCall TMRegisterScan
open TMStep Bootstrap WordKernel FaceCost

def first (s k : ℕ) (x r : Word) : Frame s (k+2) :=
  ⟨0,Fin.cons x (Fin.cons r (fun _=>[])),[]⟩

theorem contents (s k : ℕ) (x r : Word) : regs (first s k x r)=x::r::List.replicate k [] := by
  simp [regs,first,List.ofFn_succ]

def loading (k : ℕ) : P := .times (.k 16) (.plus .var (.k (k+2)))

theorem start_ok (s k : ℕ) (x r : Word) :
    ∃ t,t+regBits (first s k x r)≤(loading k).atN (x.length+r.length) ∧
      Contract (boot k) t ⟨x,r,[],[]⟩ (packed (first s k x r)) := by
  obtain ⟨t,time,ready⟩:=boot_ok k x r
  refine ⟨t,?_,?_⟩
  · simp only [regBits,contents]
    change t+(record x++(record r++bank (List.replicate k []))).length≤16*(x.length+r.length+(k+2))
    rw [empty_bank]
    simp only [List.length_append,record_size,List.length_replicate]
    omega
  · unfold packed
    rw [contents]
    simpa only [first,Fin.val_zero] using ready

def machine {s k} (g : Code s (k+2)) (run : P) :=
  TMCompile.machine g (boot k) (loading k) run

theorem execute_program {s k} (g : Code s (k+2)) (run : P) (out : Word→Word→Word)
    (realizes : ∀ x r,∃ n z,n≤run.atN (x.length+r.length) ∧ Steps g n (first s k x r) z ∧
      action g z=none ∧ z.outRev.reverse=out x r) (x r : Word) :
    (execute (machine g run) x r).val=out x r :=
  TMCompile.native _ _ _ _ _ _ (start_ok s k) realizes x r

theorem graph_trials {s k} (f : MachineModel.MapCode) (i : MachineModel.GraphCode)
    (g : Code s (k+2)) (run : P) (out : Word→Word→Word)
    (realizes : ∀ x r,∃ n z,n≤run.atN (x.length+r.length) ∧ Steps g n (first s k x r) z ∧
      action g z=none ∧ z.outRev.reverse=out x r)
    (correct : ∀ x r,RandomizedBridge.seedBits i (RandomizedBridge.mapped f x)≤r.length →
      (out x r).headD false=RandomizedBridge.answer f i x r) :
    ∃ q : WordCode,ClassesNative.SameTrials (FiniteReader.graphTrial f i) (wordKernel q) := by
  apply RandomizedBridge.compiled_trial f i (machine g run)
  intro x r h
  rw [execute_program g run out realizes]
  exact correct x r h

end MostLikelyDelaunay.Driver
