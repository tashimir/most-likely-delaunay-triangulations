-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.TMCall
import MostLikelyDelaunay.StabilityJitterBits
import MostLikelyDelaunay.RepeatedMachine
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Prime.Basic

namespace MostLikelyDelaunay.NumericScale

open Stacks TMCall WordMachine
open StackTape

private theorem even_den (q : ℚ) (k : ℕ) (hd : q.den = 2*k) :
    (2*q).num=q.num ∧ (2*q).den=k := by
  have hk : k ≠ 0 := by have := q.den_pos; omega
  have hdiv : k ∣ q.den := ⟨2,by omega⟩
  let y : ℚ := ⟨q.num,k,hk,Nat.Coprime.coprime_dvd_right hdiv q.reduced⟩
  have eq : y = 2*q := by
    rw [← Rat.num_div_den y, ← Rat.num_div_den q]
    change (q.num:ℚ)/(k:ℚ) = 2*((q.num:ℚ)/(q.den:ℚ))
    rw [hd]
    push_cast
    field_simp
  rw [← eq]
  exact ⟨rfl,rfl⟩

private theorem odd_den (q : ℚ) (k : ℕ) (hd : q.den = 2*k+1) :
    (2*q).num=2*q.num ∧ (2*q).den=q.den := by
  have hc : Nat.Coprime 2 q.den := Nat.coprime_two_left.mpr ⟨k,by omega⟩
  let y : ℚ := ⟨2*q.num,q.den,q.den_nz,by
    rw [Int.natAbs_mul]
    exact hc.mul_left q.reduced⟩
  have eq : y = 2*q := by
    rw [← Rat.num_div_den y, ← Rat.num_div_den q]
    change ((2*q.num:ℤ):ℚ)/(q.den:ℚ) = 2*((q.num:ℚ)/(q.den:ℚ))
    push_cast
    ring
  rw [← eq]
  exact ⟨rfl,rfl⟩

private def numOp (x d : Cell) : Op :=
  if d=some false ∨ x=none then .keep else .push false

private def denOp (d : Cell) : Op :=
  if d=some false then .pop else .keep

def scaleLoop : Code 0 := fun (_,x,d,w) =>
  w.map (fun _ => ⟨0,numOp x d,denOp d,.pop,none⟩)

def tapes (q : ℚ) (fuel o : Word) : Data :=
  ⟨q.num.natAbs.bits,q.den.bits,fuel,o⟩

private theorem mag_nonempty (n : ℕ) (hn : n ≠ 0) : n.bits.head? ≠ none := by
  let k := n/2
  have hk : n=2*k ∨ n=2*k+1 := by dsimp [k]; omega
  rcases hk with he | ho
  · have hkp : k ≠ 0 := by omega
    rw [he,Nat.bit0_bits k hkp]
    simp
  · rw [ho,Nat.bit1_bits]; simp

private theorem perform (q : ℚ) :
    let x:=q.num.natAbs.bits
    let r:=q.den.bits
    (numOp (top x) (top r)).apply x = (2*q).num.natAbs.bits ∧
    (denOp (top r)).apply r = (2*q).den.bits := by
  dsimp only
  let k := q.den/2
  have parity : q.den=2*k ∨ q.den=2*k+1 := by dsimp [k];omega
  rcases parity with even | odd
  · have hk : k≠0 := by have := q.den_pos; omega
    obtain ⟨ha,hb⟩ := even_den q k even
    rw [ha,hb,even,Nat.bit0_bits _ hk]
    simp [top,numOp,denOp,Op.apply]
  · obtain ⟨ha,hb⟩ := odd_den q k odd
    rw [ha,hb,odd,Nat.bit1_bits,Int.natAbs_mul]
    change _ = (2*q.num.natAbs).bits ∧ _
    by_cases z : q.num.natAbs=0
    · simp [z,Nat.zero_bits,top,numOp,denOp,Op.apply]
    · simp [Nat.bit0_bits _ z,mag_nonempty _ z,top,numOp,denOp,Op.apply]

private theorem steps (q : ℚ) (fuel o : Word) :
    Steps scaleLoop fuel.length (frame 0 (tapes q fuel o))
      (frame 0 (tapes (q*2^fuel.length) [] o)) := by
  induction fuel generalizing q with
  | nil => simp only [List.length_nil,pow_zero,mul_one]; exact .done _
  | cons b bs ih =>
    let x:=q.num.natAbs.bits
    let r:=q.den.bits
    let i : Instruction 0 := ⟨0,numOp (top x) (top r),denOp (top r),.pop,none⟩
    have step : scaleLoop (frameKey (frame 0 (tapes q (b::bs) o)))=some i := rfl
    have values:=perform q
    have next : advance (frame 0 (tapes q (b::bs) o)) i = frame 0 (tapes (2*q) bs o) := by
      exact congrArg₂ (fun a d => Frame.mk 0 a d bs o) values.1 values.2
    apply Steps.more step
    rw [next]
    simpa only [List.length_cons,pow_succ,mul_left_comm,mul_comm,mul_assoc] using ih (2*q)

theorem exact_scale (q : ℚ) (fuel o : Word) :
    Contract (fromStacks scaleLoop) (2*fuel.length) (tapes q fuel o)
      (tapes (q*2^fuel.length) [] o) :=
  of_steps scaleLoop _ _ (steps q fuel o) rfl

theorem digits_bound (q : ℚ) (e : ℕ) :
    (q*2^e).num.natAbs.bits.length + (q*2^e).den.bits.length ≤
    q.num.natAbs.bits.length + q.den.bits.length + e := by
  induction e generalizing q with
  | zero => simp
  | succ k ih =>
    have one : (2*q).num.natAbs.bits.length + (2*q).den.bits.length ≤
        q.num.natAbs.bits.length + q.den.bits.length + 1 := by
      obtain ⟨a,b⟩ := perform q
      rw [← a,← b]
      unfold numOp denOp
      split <;> split <;> simp [Op.apply] <;> omega
    have next:=ih (2*q)
    rw [show q*2^(k+1)=(2*q)*2^k by ring]
    omega

end MostLikelyDelaunay.NumericScale
