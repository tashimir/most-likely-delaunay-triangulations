-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CoinsFuel
import MostLikelyDelaunay.TMProgram

namespace MostLikelyDelaunay.CoinsFuel
open WordMachine TMCall TMProgram TMStep PolynomialBounds FaceCost

def startFrame (d : ℕ) (x r out : Word) := image (0 : Fin (d+12+1)) (bank x r [] 0 0 0 0) out
def endFrame (d : ℕ) (x r out : Word) := image (label d 11) (bank x r [] 0 0 0 ((x.length+r.length+2)^d)) out

theorem input_bits (d : ℕ) (x r out : Word) : regBits (startFrame d x r out)=2*(x.length+r.length)+13 := by
  unfold regBits
  rw [TMRegisters.bank_length]
  have s : regs (startFrame d x r out)=[x,r,[],[],[],[],[],[],[],[],[],[],[]] := rfl
  rw [s]
  simp

theorem native_generate (d : ℕ) : ∃ C j : ℕ,∀ x r out : Word,∃ n≤C*(x.length+r.length+1)^j,
    Contract (program (code d)) n (packed (startFrame d x r out)) (stopped (endFrame d x r out)) := by
  obtain ⟨a,b,source⟩:=spent_poly d
  let s:P:=.plus (.plus (.times (.k 2) .var) (.k 13))
    (.plus (.times (.k a) (powP (.plus .var (.k 1)) b)) (.k 1))
  let p:P:=.times (.k (work (d+12) 13 (1+2*13)+2)) (powP s 2)
  obtain ⟨C,j,h⟩:=p.power
  refine ⟨C,j,?_⟩
  intro x r out
  let m:=x.length+r.length
  let time:=spent d m
  let i:=startFrame d x r out
  obtain ⟨path,halt⟩:=generate d x r out
  obtain ⟨n,le,ok⟩:=program_ok (code d) path halt
  refine ⟨n,?_,ok⟩
  have step:=le.trans (quadratic (d+12) 13 time (regBits i))
  have inlen : regBits i=2*m+13 := input_bits d x r out
  have T: time≤a*(m+1)^b:=source m
  have B : regBits i+time+1≤s.atN m := by rw [inlen]; simp only [s,P.atN,powP_at];omega
  exact (step.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left B 2))).trans (by
    simpa only [p,P.atN,powP_at] using h m)

end MostLikelyDelaunay.CoinsFuel
