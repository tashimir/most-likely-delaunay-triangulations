-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.CoinsPoly
import MostLikelyDelaunay.Driver

namespace MostLikelyDelaunay.CoinsPoly
open WordMachine Registers TMTable CoinsFuel TMCall
open TMProgram TMStep Driver FaceCost

theorem input_eq (s : ℕ) (x r : Word) : first s 11 x r=image 0 (clean x r 0) [] := by
  unfold first image
  congr 1
  funext j
  fin_cases j <;> rfl

def nativeRoutine (p : P) := seq (Bootstrap.boot 11) (program (evaluator p).program)
def nativeBound (p : P) := TMCompile.budget (evaluator p).s 13 (loading 11) (evaluator p).cap

theorem native_evaluate (p : P) (x r : Word) : ∃ (n : ℕ) (q : State (evaluator p).s),
    n≤(nativeBound p).atN (x.length+r.length) ∧
    Contract (nativeRoutine p) n ⟨x,r,[],[]⟩ (stopped (image q (clean x r (p.atN x.length)) [])) := by
  let s:=(evaluator p).s
  let m:=x.length+r.length
  obtain ⟨t,ht,start⟩:=start_ok s 11 x r
  rw [input_eq] at start ht
  obtain ⟨i,q,hi,route,halt⟩:=evaluate p x r []
  obtain ⟨u,hu,run⟩:=program_ok _ route halt
  have pmono:=(evaluator p).cap.monotone (show x.length≤m by dsimp [m];omega)
  have room : regBits (image (0:State s) (clean x r 0) [])+i+1≤(loading 11).atN m+(evaluator p).cap.atN m+1 := by
    change t+_≤(loading 11).atN m at ht
    omega
  have bound : u≤(work s 13 (1+2*13)+2)*((loading 11).atN m+(evaluator p).cap.atN m+1)^2 :=
    (hu.trans (quadratic s 13 i _)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room 2))
  refine ⟨t+(u+1),q,?_,start.seq run⟩
  change t+_≤(loading 11).atN m at ht
  change t+(u+1)≤(loading 11).atN m+((work s 13 (1+2*13)+2)*((loading 11).atN m+(evaluator p).cap.atN m+1)^2+1)
  omega

end MostLikelyDelaunay.CoinsPoly
