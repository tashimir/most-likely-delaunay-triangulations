-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.FaceCode
import MostLikelyDelaunay.SamplingLimits
import MostLikelyDelaunay.TypeMaximum
import MostLikelyDelaunay.CellHalting

namespace MostLikelyDelaunay.Execution
open WordMachine (Machine Word)
open Planar SampleSize Reduction FairCoins LayoutCode

abbrev coins (s : ℕ) (ε δ : ℚ) := draws ε δ * (SeedDim s * indexBits (s+1) ε)

def Prints (p : Machine) (input random answer : Word) (time : ℕ) : Prop :=
  let R:=CellHalting.routine p
  ∃ steps last,steps≤time ∧ TMTable.Runs R.control steps
    (WordMachine.start (TMTable.compile R.control 0) input random) last ∧
    R.control (TMTable.key last)=none ∧ last.outRev.reverse=answer

abbrev InputEncoding := ∀ {s : ℕ}, Centres s → Columns s → ℚ → ℚ → Word

def Specification (p : Machine) (data : InputEncoding) : Prop :=
  ∃ C d : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) {ε δ : ℚ},
    0<ε → ε≤1 → 0<δ → δ<1 →
    let x:=data c v ε δ
    let time:=C*(SamplingLimits.measure (s+1) x.length ε δ)^d
    let b:=coins s ε δ
    let prob:=GaussianBins.probability (original c v)
    (∀ w : Tape b,Fallback.Valid (output c v ε δ w) ∧
      Prints p x (List.ofFn w) (enc (FaceCode.code (s+1) (output c v ε δ w))) time) ∧
    1-(δ:ℝ) ≤ (count (fun w : Tape b=>∃ t : Faces (s+1),Fallback.Valid t ∧
      Prints p x (List.ofFn w) (enc (FaceCode.code (s+1) t)) time ∧
      TypeMaximum.optimum prob-(ε:ℝ)≤prob t):ℝ)/(2:ℝ)^b

theorem coin_time {s : ℕ} (l : ℕ) {ε δ : ℚ} (he : 0<ε) (het : ε≤1) :
    l+coins s ε δ+1≤513*SamplingLimits.measure (s+1) l ε δ^9 := by
  let m:=SamplingLimits.measure (s+1) l ε δ
  have hb:=SamplingLimits.bits_poly (n:=s+1) (by omega) (δ:=δ) l he het
  have eq : coins s ε δ=SamplingBudget.bits (s+1) ε δ := by
    unfold coins SeedDim SamplingBudget.bits
    rw [show 2*s+1+1=(s+1)+(s+1) by omega]
  rw [eq]
  have hl : l+1≤m := by unfold m SamplingLimits.measure;omega
  have hp:=Nat.le_self_pow (by decide : 9≠0) m
  change _≤513*m^9
  change _≤512*m^9 at hb
  omega

theorem of_exact (p : Machine) (data : InputEncoding)
    (exact_run : ∀ {s : ℕ} (c : Centres s) (v : Columns s) {ε δ : ℚ},
      0<ε → ε≤1 → 0<δ → δ<1 → ∀ w : Tape (coins s ε δ),
      (WordMachine.execute p (data c v ε δ) (List.ofFn w)).val=
        enc (FaceCode.code (s+1) (output c v ε δ w))) : Specification p data := by
  obtain ⟨C,d,run⟩:=CellHalting.polynomial_steps p
  refine ⟨C*513^d,9*d,?_⟩
  intro s c v ε δ he het hd hdt
  let x:=data c v ε δ
  let m:=SamplingLimits.measure (s+1) x.length ε δ
  have all_runs (w : Tape (coins s ε δ)) : Prints p x (List.ofFn w)
      (enc (FaceCode.code (s+1) (output c v ε δ w))) (C*513^d*m^(9*d)) := by
    obtain ⟨k,last,time,path,halt,printed⟩:=run x (List.ofFn w)
    rw [List.length_ofFn] at time
    refine ⟨k,last,?_,path,halt,printed.trans (exact_run c v he het hd hdt w)⟩
    calc
      k ≤ C*(x.length+coins s ε δ+1)^d := time
      _ ≤ C*(513*m^9)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (coin_time _ he het) _)
      _ = C*513^d*m^(9*d) := by rw [mul_pow,←pow_mul,Nat.mul_assoc]
  constructor
  · intro w
    exact ⟨valid c v ε δ w,all_runs w⟩
  · have h:=TypeMaximum.additive_success_probability c v he hd hdt
    apply h.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply count_mono
    intro w hw
    exact ⟨output c v ε δ w,valid c v ε δ w,all_runs w,hw⟩

end MostLikelyDelaunay.Execution
