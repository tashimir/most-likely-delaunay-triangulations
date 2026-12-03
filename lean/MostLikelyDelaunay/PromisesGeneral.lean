-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.Promises
import MostLikelyDelaunay.Grid

namespace MostLikelyDelaunay.PromisesGeneral
open WordMachine LayoutCode BinaryOps Planar
open Execution Sites FairCoins Reduction Grid GridCurves

def lower : Op ℕ ℚ :=
  let logn:=MarkAxis.binary.comp SamplingBudget.clog
  let digits:=(konst 2).add (((konst 4).pair logn).comp LatticeNormalize.mulU)
  let e:=(konst 1).add (((var.add var).pair digits).comp LatticeNormalize.mulU)
  (((konst (N.mk 1)).pair (konst (N.mk 0))).pair (e.comp BinarySearch.power)).comp
    RationalMachine.asRat

theorem lower_val (n : ℕ) : lower.val n=low n := by
  change ((1:ℚ)-0)/(2^(1+(n+n)*(2+4*SamplingBudget.clog.val ⟨n⟩)):ℕ)=_
  rw [SamplingBudget.clog_val]
  simp [low,exponent,digitCount,two_mul]

def prepare : Op Data Data :=
  let low:=fst.comp (length.comp lower)
  let ε:=RationalMachine.mul snd.L low
  fst.pair (ε.pair snd.R)

theorem prepare_val {s : ℕ} (c : Centres s) (v : Columns s) (a δ : ℚ) :
    prepare.val (SamplingMachine.input c v a δ)=SamplingMachine.input c v (a*low (s+1)) δ := by
  change (sites c v,a*lower.val (sites c v).length,δ)=_
  rw [show (sites c v).length=s+1 from List.length_ofFn,lower_val]
  rfl

def machine : Machine := Compose.machine prepare.tm SamplingMachine.machine

def request : Op Data N := prepare.comp CoinBudget.request

theorem coin_count {s : ℕ} (c : Centres s) (v : Columns s) {a δ : ℚ} (ha : 0<a) (hd : 0<δ) :
    (request.val (SamplingMachine.input c v a δ)).n=coins s (a*low (s+1)) δ := by
  simp only [request,Op.comp,prepare_val]
  exact CoinBudget.exact c v (mul_pos ha (low_pos _)) hd

private theorem scale (n l : ℕ) (a δ : ℚ) :
    SamplingLimits.measure n l (a*low n) δ ≤
      2^exponent n * SamplingLimits.measure n l a δ := by
  let K:=2^exponent n
  have hk : 1≤K := Nat.one_le_pow _ _ (by decide)
  have scaled : ⌈1/(a*low n)⌉₊ ≤ K*⌈1/a⌉₊ := by
    apply Nat.ceil_le.mpr
    push_cast
    have ident : 1/(a*low n)=(K:ℚ)*(1/a) := by
      simp [K,low]
    rw [ident]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have rest : n+l+SampleSize.confidence δ+1 ≤ K*(n+l+SampleSize.confidence δ+1) :=
    Nat.le_mul_of_pos_left _ hk
  change _≤K*_
  unfold SamplingLimits.measure
  rw [show n+l+⌈1/a⌉₊+SampleSize.confidence δ+1 =
      (n+l+SampleSize.confidence δ+1)+⌈1/a⌉₊ by omega,Nat.mul_add]
  omega

private theorem runs :
    ∃ C d : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) {a δ : ℚ},
    0<a → a≤1 → 0<δ → δ<1 →
    let ε:=a*low (s+1)
    let x:=enc (SamplingMachine.input c v a δ)
    let W:=SamplingLimits.measure (s+1) x.length a δ
    ∀ w : Tape (coins s ε δ), Prints machine x (List.ofFn w)
      (Promises.faceWord (output c v ε δ w)) (2^(exponent (s+1)*d)*(C*W^d)) := by
  obtain ⟨C,d,run⟩:=CellHalting.polynomial_steps machine
  refine ⟨C*513^d,9*d,?_⟩
  intro s c v a δ ha ha' hd hd'
  dsimp only
  intro w
  let n:=s+1
  let x:=enc (SamplingMachine.input c v a δ)
  let W:=SamplingLimits.measure n x.length a δ
  obtain ⟨he,he'⟩:=Promises.tolerance_bounds false ha ha' (low_pos n) (low_le_one n)
  change 0<a*low n at he
  change a*low n≤1 at he'
  obtain ⟨t,z,ht,path,halt,ans⟩:=run x (List.ofFn w)
  rw [List.length_ofFn] at ht
  have total : x.length+coins s (a*low n) δ+1 ≤ 513*((2^exponent n)*W)^9 :=
    (coin_time x.length he he').trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (scale n x.length a δ) _))
  refine ⟨t,z,?_,path,halt,?_⟩
  · calc t ≤ C*(x.length+coins s (a*low n) δ+1)^d := ht
         _ ≤ C*(513*((2^exponent n)*W)^9)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left total _)
         _ = 2^(exponent n*(9*d))*(C*513^d*W^(9*d)) := by
           simp only [mul_pow,←pow_mul,Nat.mul_assoc]
           ac_rfl
  · refine ans.trans ?_
    rw [machine,Compose.exact_result,prepare.run,prepare_val]
    exact SamplingMachine.exact_run c v he he' hd hd' w

theorem relative :
    ∃ C d : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) {a δ : ℚ},
    (∀ j,GenericInputMap.det (realPoint (v j 0)) (realPoint (v j 1))≠0) →
    0<a → a≤1 → 0<δ → δ<1 →
    let p:=GaussianBins.probability (original c v)
    let ε:=a*low (s+1)
    let x:=enc (SamplingMachine.input c v a δ)
    let W:=SamplingLimits.measure (s+1) x.length a δ
    let b:=coins s ε δ
    let time:=2^(exponent (s+1)*d)*(C*W^d)
    1-(δ:ℝ)≤(count (fun w : Tape b=>∃ t : Faces (s+1),Fallback.Valid t ∧
      Prints machine x (List.ofFn w) (Promises.faceWord t) time ∧
      (1-(a:ℝ))*TypeMaximum.optimum p≤p t):ℝ)/(2:ℝ)^b := by
  obtain ⟨C,d,run⟩:=runs
  refine ⟨C,d,?_⟩
  intro s c v a δ nonsingular ha ha' hd hd'
  dsimp only
  let p:=GaussianBins.probability (original c v)
  obtain ⟨t,_,attains⟩:=(TypeMaximum.types (s+1)).exists_mem_eq_sup' (TypeMaximum.nonempty_types _) p
  change TypeMaximum.optimum p=p t at attains
  have lower:= (lower_optimum c v nonsingular).trans_eq attains
  have h:=LowerBoundPromise.relative c v t ha (low_pos _) hd hd' lower
  have pos : (0:ℝ)<δ:=by exact_mod_cast hd
  apply (show 1-(δ:ℝ)≤1-(δ:ℝ)/2 by linarith).trans
  apply h.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply count_mono
  intro w good
  exact ⟨_,valid c v _ _ w,run c v ha ha' hd hd' w,attains.symm ▸ good⟩

end MostLikelyDelaunay.PromisesGeneral
