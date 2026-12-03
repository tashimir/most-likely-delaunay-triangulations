-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SiteFractions
import MostLikelyDelaunay.Iterate
import MostLikelyDelaunay.Enumerated

namespace MostLikelyDelaunay.SitePowers
open LayoutCode BinaryOps WordMachine SiteFractions
open CompileUnary (tally)
open Fold (call invoke)
open Enumerated

private def factor (b : ℕ) : Op N N := (var.pair (konst (N.mk b))).comp BinaryMul.product
private def W : FaceCost.P := .times (.k 4) (.plus .var (.k 1))
private def program (b : ℕ) := call (EmptyMachine.fixed (1:ℕ).bits) BuildCircuit.input.machine
  (Iterate.machine (factor b).tm W)

theorem emits (b k : ℕ) (hb : b≤8) : (execute (program b) (tally k) []).val=(b^k).bits := by
  have go:=Iterate.trace (factor b).tm W (1:ℕ).bits (tally k) (fun i=>(b^i).bits)
    (by simp) (fun i _=>by rw [pow_succ]; exact (factor b).run (N.mk (b^i))) (by
      intro i hi
      change (b^i).bits.length≤4*((1:ℕ).bits.length+(List.replicate k true).length+1)
      rw [Nat.size_eq_bits_len,List.length_replicate]
      apply Nat.size_le.mpr
      have bsize : b^i ≤ 2^(3*i) := by rw [pow_mul];exact Nat.pow_le_pow_left hb i
      have ex : 3*i < 4*((1:ℕ).bits.length+k+1) := by
        change i≤(List.replicate k true).length at hi
        rw [List.length_replicate] at hi; omega
      exact lt_of_le_of_lt bsize (Nat.pow_lt_pow_right (by decide) ex))
  rw [program,invoke,EmptyMachine.fixed_ok,BuildCircuit.Wire.correct,BuildCircuit.val_input,go]
  simp [tally]

def power (b : ℕ) (h : b≤8) : Op ℕ N := ⟨fun k=>⟨b^k⟩,program b,fun k=>emits b k h⟩

abbrev Ratio := N×N
def dyadic : Op ℕ Ratio := (konst (N.mk 1)).pair (power 2 (by decide))
def args (e : Entry) := 2*e.1+e.2.1
def dep : Op Entry ℕ := (fst.add fst).add snd.L
def field : Op Entry Frac :=
  let top:=snd.R.comp (power 5 (by decide))
  let k:=dep.add (snd.R.add snd.R)
  (top.pair (konst (N.mk 0))).pair (k.comp (power 2 (by decide)))

theorem dyadic_value (k : ℕ) : ((dyadic.val k).1.n:ℚ)/(dyadic.val k).2.n=scale k := by
  change (1:ℚ)/(↑(2^k:ℕ))=(1/2)^k
  push_cast
  simp [one_div]

theorem field_value (e : Entry) : proper (field.val e) ∧
    val (field.val e)=FieldGrid.field (FieldGrid.dyadicStart (args e)) e.2.2 := by
  obtain ⟨a,b,j⟩:=e
  change (2^(a+a+b+(j+j)):ℕ)≠0 ∧
    (((5^j:ℕ):ℚ)-0)/((2^(a+a+b+(j+j)):ℕ):ℚ)=(1/2:ℚ)^(2*a+b)*(5/4)^j
  constructor
  · positivity
  · push_cast
    rw [two_mul,pow_add (2:ℚ) (a+a+b),pow_add (2:ℚ) j,div_pow,div_pow,one_pow,sub_zero]
    rw [show (4:ℚ)^j=2^j*2^j by rw [←mul_pow];norm_num]
    ring

end MostLikelyDelaunay.SitePowers
