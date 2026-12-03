-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.AdditiveSampling
import MostLikelyDelaunay.CoinBudget
import MostLikelyDelaunay.LowerBoundPromise

namespace MostLikelyDelaunay.Promises
open LayoutCode WordMachine Planar SampleSize
open Execution FairCoins Reduction

abbrev Raw := List Sites.Site × ℚ × ℚ × ℚ

def input {s : ℕ} (c : Centres s) (v : Columns s) (a low δ : ℚ) : Raw :=
  (Sites.sites c v,a,low,δ)

theorem encoded_length {s : ℕ} (c : Centres s) (v : Columns s) (a low δ : ℚ) :
    (enc (input c v a low δ)).length ≤
      64*(InputBits.binaryLength (SamplingMachine.input c v a δ)+
        InputBits.rationalBits low+1) := by
  have base:=InputBits.encoded_le (SamplingMachine.input c v a δ)
  have extra:=InputBits.rational_length low
  change (enc (Sites.sites c v,a,δ)).length≤_ at base
  change (enc (Sites.sites c v,a,low,δ)).length≤_
  simp only [SamplerLoop.len_pair] at base ⊢
  omega

def tolerance (recovery : Bool) (a low : ℚ) : ℚ :=
  if recovery then low*a/2 else a*low

def prepare (recovery : Bool) : Op Raw Sites.Data :=
  let ε := if recovery then
    RationalMachine.divQ (RationalMachine.mul snd.R.L snd.L) (konst 2)
    else RationalMachine.mul snd.L snd.R.L
  fst.pair (ε.pair snd.R.R)

theorem prepare_val (r : Bool) (x : Raw) :
    (prepare r).val x=(x.1,tolerance r x.2.1 x.2.2.1,x.2.2.2) := by cases r <;> rfl

def machine (r : Bool) : Machine := Compose.machine (prepare r).tm SamplingMachine.machine

def request (r : Bool) : Op Raw BinaryOps.N := (prepare r).comp CoinBudget.request

theorem coins_computed (r : Bool) {s : ℕ} (c : Centres s) (v : Columns s) {a low δ : ℚ}
    (he : 0<tolerance r a low) (hd : 0<δ) :
    ((request r).val (input c v a low δ)).n=coins s (tolerance r a low) δ := by
  simp only [request,Op.comp,prepare_val]
  exact CoinBudget.exact c v he hd

theorem tolerance_bounds (r : Bool) {a low : ℚ} (ha : 0<a) (ha' : a≤1)
    (hl : 0<low) (hl' : low≤1) : 0<tolerance r a low ∧ tolerance r a low≤1 := by
  have h := mul_le_mul ha' hl' hl.le (by norm_num : (0:ℚ)≤1)
  have k:=mul_pos ha hl
  cases r <;> simp only [tolerance,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> nlinarith

def budget (n l : ℕ) (a low δ : ℚ) : ℕ :=
  n+l+2*⌈1/a⌉₊*⌈1/low⌉₊+confidence δ+1

theorem budget_ge (r : Bool) (n l : ℕ) {a low : ℚ} (ha : 0<a) (hl : 0<low) (δ : ℚ) :
    SamplingLimits.measure n l (tolerance r a low) δ ≤ budget n l a low δ := by
  have product:=mul_le_mul (Nat.le_ceil (1/a)) (Nat.le_ceil (1/low))
    (by positivity : (0:ℚ)≤1/low) (by positivity)
  have he : 1/(tolerance r a low)≤2*(1/a)*(1/low) := by
    cases r <;> simp [tolerance] <;> field_simp <;> nlinarith [mul_pos ha hl]
  have ceil : ⌈1/(tolerance r a low)⌉₊ ≤ 2*⌈1/a⌉₊*⌈1/low⌉₊ := by
    apply Nat.ceil_le.mpr
    push_cast
    exact he.trans (by linarith only [product])
  unfold SamplingLimits.measure budget
  omega

def faceWord {n : ℕ} (t : Faces n) := enc (FaceCode.code n t)

theorem runs (r : Bool) :
    ∃ C d : ℕ, ∀ {s : ℕ} (c : Centres s) (v : Columns s) {a low δ : ℚ},
    0<a → a≤1 → 0<low → low≤1 → 0<δ → δ<1 →
    let ε:=tolerance r a low
    let x:=enc (input c v a low δ)
    ∀ w : Tape (coins s ε δ), Prints (machine r) x (List.ofFn w)
      (faceWord (output c v ε δ w)) (C*(budget (s+1) x.length a low δ)^d) := by
  obtain ⟨C,d,run⟩:=CellHalting.polynomial_steps (machine r)
  refine ⟨C*513^d,9*d,?_⟩
  intro s c v a low δ ha ha' hl hl' hd hd'
  dsimp only
  intro w
  let x:=enc (input c v a low δ)
  let ε:=tolerance r a low
  let B:=budget (s+1) x.length a low δ
  obtain ⟨he,he'⟩:=tolerance_bounds r ha ha' hl hl'
  obtain ⟨t,z,ht,path,halt,ans⟩:=run x (List.ofFn w)
  rw [List.length_ofFn] at ht
  have total : x.length+coins s ε δ+1≤513*B^9 :=
    (coin_time x.length he he').trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (budget_ge r (s+1) x.length ha hl δ) _))
  refine ⟨t,z,?_,path,halt,?_⟩
  · calc t ≤ C*(x.length+coins s ε δ+1)^d := ht
         _ ≤ C*(513*B^9)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left total _)
         _ = C*513^d*B^(9*d) := by rw [mul_pow,←pow_mul,Nat.mul_assoc]
  · refine ans.trans ?_
    rw [machine,Compose.exact_result,(prepare r).run,prepare_val]
    exact SamplingMachine.exact_run c v he he' hd hd' w

private theorem extend_probability {b : ℕ} {A B : Tape b → Prop} {δ : ℚ} (hd : 0<δ)
    (bound : 1-(δ:ℝ)/2≤(count A:ℝ)/(2:ℝ)^b) (incl : ∀ w,A w→B w) :
    1-(δ:ℝ)≤(count B:ℝ)/(2:ℝ)^b := by
  have pos : (0:ℝ)<δ:=by exact_mod_cast hd
  apply (show 1-(δ:ℝ)≤1-(δ:ℝ)/2 by linarith).trans
  exact bound.trans (div_le_div_of_nonneg_right (by exact_mod_cast count_mono incl) (by positivity))

theorem relative :
    ∃ C d : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) {a low δ : ℚ},
    0<a → a≤1 → 0<low → low≤1 → 0<δ → δ<1 →
    let p:=GaussianBins.probability (original c v)
    (low:ℝ)≤TypeMaximum.optimum p →
    let ε:=a*low
    let x:=enc (input c v a low δ)
    let b:=coins s ε δ
    let time:=C*(budget (s+1) x.length a low δ)^d
    1-(δ:ℝ)≤(count (fun w : Tape b=>∃ t : Faces (s+1),Fallback.Valid t ∧
      Prints (machine false) x (List.ofFn w) (faceWord t) time ∧
      (1-(a:ℝ))*TypeMaximum.optimum p≤p t):ℝ)/(2:ℝ)^b := by
  obtain ⟨C,d,run⟩:=runs false
  refine ⟨C,d,?_⟩
  intro s c v a low δ ha ha' hl hl' hd hd'
  dsimp only
  intro hlow
  let p:=GaussianBins.probability (original c v)
  obtain ⟨t,_,attains⟩:=(TypeMaximum.types (s+1)).exists_mem_eq_sup' (TypeMaximum.nonempty_types _) p
  change TypeMaximum.optimum p=p t at attains
  have h:=LowerBoundPromise.relative c v t ha hl hd hd' (hlow.trans_eq attains)
  apply extend_probability hd h
  intro w good
  exact ⟨_,valid c v _ _ w,run c v ha ha' hl hl' hd hd' w,attains.symm ▸ good⟩

theorem recovery :
    ∃ C d : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) (target : Faces (s+1)) {γ low δ : ℚ},
    0<γ → γ≤1 → 0<low → low≤1 → 0<δ → δ<1 →
    let p:=GaussianBins.probability (original c v)
    (low:ℝ)≤p target → (∀ t,Fallback.Valid t → t≠target → p t≤(1-(γ:ℝ))*p target) →
    let ε:=low*γ/2
    let x:=enc (input c v γ low δ)
    let b:=coins s ε δ
    let time:=C*(budget (s+1) x.length γ low δ)^d
    1-(δ:ℝ)≤(count (fun w : Tape b=>Prints (machine true) x (List.ofFn w)
      (faceWord target) time):ℝ)/(2:ℝ)^b := by
  obtain ⟨C,d,run⟩:=runs true
  refine ⟨C,d,?_⟩
  intro s c v target γ low δ hg hg' hl hl' hd hd'
  dsimp only
  intro hlow gap
  have h:=LowerBoundPromise.recover c v target hl hg hd hd' hlow gap
  dsimp only at h
  apply extend_probability hd h
  intro w good
  have hrun := run c v hg hg' hl hl' hd hd' w
  change Prints _ _ (List.ofFn w) (faceWord (output c v (low*γ/2) δ w)) _ at hrun
  rwa [good] at hrun

end MostLikelyDelaunay.Promises
