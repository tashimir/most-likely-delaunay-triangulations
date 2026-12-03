-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.AdditiveSampling
import MostLikelyDelaunay.DeterministicMachine

namespace MostLikelyDelaunay.ComplementsAdditive
open WordMachine TMTable LayoutCode Planar FairCoins

theorem draws_bounds {ε δ : ℚ} (he : 0<ε) (het : ε≤1) (hd : 0<δ) (small : δ<1) :
    32*Real.log (2/(δ:ℝ))/(ε:ℝ)^2≤(SampleSize.draws ε δ:ℝ) ∧
      (SampleSize.draws ε δ:ℝ)≤99*Real.log (2/(δ:ℝ))/(ε:ℝ)^2 := by
  have e : (0:ℝ)<ε := by exact_mod_cast he
  have e1 : (ε:ℝ)≤1 := by exact_mod_cast het
  have d : (0:ℝ)<δ := by exact_mod_cast hd
  have d1 : (δ:ℝ)<1 := by exact_mod_cast small
  rw [SampleSize.draws_exact hd]
  push_cast
  have e2 : 0<(ε:ℝ)^2 := by positivity
  have e21 : (ε:ℝ)^2≤1 := by nlinarith
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have l2u : Real.log 2<1 := by have:=Real.log_two_lt_d9;norm_num at this;linarith
  have l2l : 2/3<Real.log 2 := by have:=Real.log_two_gt_d9;norm_num at this;linarith
  have two : 2≤2/(δ:ℝ) := by rw [le_div_iff₀ d];linarith
  have big : Real.log 2≤Real.log (2/(δ:ℝ)) := Real.log_le_log (by norm_num) two
  set Lg:=Real.log (2/(δ:ℝ)) with hLg
  set X:=32/(ε:ℝ)^2 with hX
  set Y:=Lg/Real.log 2 with hY
  have X0 : 0≤X := by positivity
  have Y1 : 1≤Y := by rw [hY,le_div_iff₀ l2];linarith
  have YL : Lg≤Y := by rw [hY,le_div_iff₀ l2];nlinarith
  have YU : 2*Y≤3*Lg := by
    have : Y*Real.log 2=Lg := by rw [hY];field_simp
    nlinarith
  have XU : X+1≤33/(ε:ℝ)^2 := by
    have : 1≤1/(ε:ℝ)^2 := by rw [le_div_iff₀ e2];linarith
    have h33 : 33/(ε:ℝ)^2=X+1/(ε:ℝ)^2 := by rw [hX];ring
    rw [h33]
    linarith
  have cx := Nat.le_ceil X
  have cy := Nat.le_ceil Y
  have cx' := Nat.ceil_lt_add_one X0
  have cy' := Nat.ceil_lt_add_one (by linarith : (0:ℝ)≤Y)
  constructor
  · have h1 : 32*Lg/(ε:ℝ)^2=X*Lg := by rw [hX];ring
    rw [h1]
    calc X*Lg≤X*Y := mul_le_mul_of_nonneg_left YL X0
      _≤_ := mul_le_mul cx cy (by linarith) (by positivity)
  · have h1 : 99*Lg/(ε:ℝ)^2=(33/(ε:ℝ)^2)*(3*Lg) := by ring
    rw [h1]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem blocks_independent (N b : ℕ) (A : Fin N→Tape b→Prop) :
    count (fun w : Tape (N*b)=>∀ i,A i (CoinSampling.blocks N b w i))=∏ i,count (A i) := by
  classical
  unfold count
  rw [←Finset.card_map (CoinSampling.blocks N b).toEmbedding,←Fintype.card_piFinset]
  congr 1
  ext z
  simp only [Finset.mem_map_equiv,Finset.mem_filter,Finset.mem_univ,true_and,
    Fintype.mem_piFinset,Equiv.apply_symm_apply]

theorem blocks_probability (N b : ℕ) (A : Fin N→Tape b→Prop) :
    (count (fun w : Tape (N*b)=>∀ i,A i (CoinSampling.blocks N b w i)):ℝ)/(2:ℝ)^(N*b)=
      ∏ i,(count (A i):ℝ)/(2:ℝ)^b := by
  rw [blocks_independent,Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,pow_mul']

theorem additive_sampling_realizations :
    Execution.Specification SamplingMachine.machine (@AdditiveSampling.encodeInput) ∧
    (∀ {s : ℕ} (c : Centres s) (v : Columns s) (ε δ : ℚ) (w : Tape (Execution.coins s ε δ)),
      output c v ε δ w=EmpiricalSelection.validMode (List.ofFn fun i=>rounded c v ε
        (CoinSampling.blocks (SampleSize.draws ε δ) _ w i)) (backup s)) ∧
    (∀ {s : ℕ} (ε δ : ℚ)
      (A : Fin (SampleSize.draws ε δ)→Tape (SeedDim s*SampleSize.indexBits (s+1) ε)→Prop),
      (count (fun w : Tape (Execution.coins s ε δ)=>
        ∀ i,A i (CoinSampling.blocks _ _ w i)):ℝ)/(2:ℝ)^(Execution.coins s ε δ)=
        ∏ i,(count (A i):ℝ)/(2:ℝ)^(SeedDim s*SampleSize.indexBits (s+1) ε)) ∧
    (∀ ε δ : ℚ,0<ε → ε≤1 → 0<δ → δ<1 →
      32*Real.log (2/(δ:ℝ))/(ε:ℝ)^2≤(SampleSize.draws ε δ:ℝ) ∧
      (SampleSize.draws ε δ:ℝ)≤99*Real.log (2/(δ:ℝ))/(ε:ℝ)^2) :=
  ⟨AdditiveSampling.additive_sampling_guarantee,fun _ _ _ _ _=>rfl,fun _ _ A=>blocks_probability _ _ A,
    fun _ _ he het hd small=>draws_bounds he het hd small⟩

theorem deterministic_time : ∃ K a : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) {ε : ℚ},
    0<ε → ε≤1 →
    let n:=s+1
    let x:=DeterministicMachine.input c v ε
    let p:=GaussianBins.probability (original c v)
    ∃ t : Reduction.Faces n,Fallback.Valid t ∧
      TypeMaximum.optimum p-(ε:ℝ)≤p t ∧
      ∃ (steps : ℕ) (last : _),(steps:ℝ)≤K*((x.length:ℝ)+1)^a*(2*(n:ℝ)/ε)^(15*n*a) ∧
        Runs DeterministicMachine.routine.control steps
          (start (compile DeterministicMachine.routine.control 0) x []) last ∧
        DeterministicMachine.routine.control (key last)=none ∧
        last.outRev.reverse=enc (Faces.code n t) := by
  obtain ⟨C,a,H⟩:=DeterministicMachine.deterministic
  refine ⟨C*3^a,a,?_⟩
  intro s c v ε he hs
  have h:=H c v he hs
  dsimp only at h ⊢
  obtain ⟨t,valid,add,qb,steps,last,cost,path,halt,out⟩:=h
  refine ⟨t,valid,add,steps,last,?_,path,halt,out⟩
  set n:=s+1 with hn
  set q:=SampleSize.bins n ε with hq
  set L:=(DeterministicMachine.input c v ε).length with hL
  have e : (0:ℝ)<ε := by exact_mod_cast he
  have e1 : (ε:ℝ)≤1 := by exact_mod_cast hs
  have n1 : (1:ℝ)≤n := by rw [hn];push_cast;linarith [(Nat.cast_nonneg s : (0:ℝ)≤s)]
  set R:=2*(n:ℝ)/ε with hR
  have R2 : 2≤R := by rw [hR,le_div_iff₀ e];linarith
  have R1 : 1≤R := by linarith
  have qr : (q:ℝ)<8*(n:ℝ)^4/ε := by exact_mod_cast qb
  have nR : (n:ℝ)/ε≤R := by rw [hR];apply div_le_div_of_nonneg_right _ e.le;linarith
  have e4 : (ε:ℝ)^4≤ε := by
    calc (ε:ℝ)^4≤(ε:ℝ)^1 := pow_le_pow_of_le_one e.le e1 (by norm_num)
      _=ε := pow_one _
  have small4 : (n:ℝ)^4/ε≤((n:ℝ)/ε)^4 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) e4
  have R4 : ((n:ℝ)/ε)^4≤R^4 := pow_le_pow_left₀ (by positivity) nR 4
  have R3 : (8:ℝ)≤R^3 := by
    have:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) R2 3
    norm_num at this
    exact this
  have q7 : (q:ℝ)≤R^7 := by
    have p4 : 0≤R^4 := by positivity
    calc (q:ℝ)≤8*(n:ℝ)^4/ε := qr.le
      _=8*((n:ℝ)^4/ε) := by ring
      _≤8*R^4 := by linarith
      _≤R^3*R^4 := mul_le_mul_of_nonneg_right R3 p4
      _=R^7 := by ring
  have qq : (q:ℝ)^(2*n)≤R^(15*n) := by
    calc (q:ℝ)^(2*n)≤(R^7)^(2*n) := pow_le_pow_left₀ (by positivity) q7 _
      _=R^(14*n) := by rw [←pow_mul];ring_nf
      _≤R^(15*n) := pow_le_pow_right₀ R1 (by omega)
  have nn : (n:ℝ)≤R^(15*n) := by
    have t2 : (n:ℝ)<2^n := by exact_mod_cast Nat.lt_two_pow_self
    calc (n:ℝ)≤2^n := t2.le
      _≤R^n := pow_le_pow_left₀ (by norm_num) R2 _
      _≤R^(15*n) := pow_le_pow_right₀ R1 (by omega)
  have P1 : 1≤R^(15*n) := one_le_pow₀ R1
  have L0 : (0:ℝ)≤L := Nat.cast_nonneg _
  have base : ((L+n+q^(2*n)+1:ℕ):ℝ)≤3*((L:ℝ)+1)*R^(15*n) := by
    push_cast
    have a1 : (L:ℝ)+1≤((L:ℝ)+1)*R^(15*n) := le_mul_of_one_le_right (by linarith) P1
    have a2 : R^(15*n)≤((L:ℝ)+1)*R^(15*n) := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith
  have costR : (steps:ℝ)≤C*((L+n+q^(2*n)+1:ℕ):ℝ)^a := by exact_mod_cast cost
  calc (steps:ℝ)≤C*((L+n+q^(2*n)+1:ℕ):ℝ)^a := costR
    _≤C*(3*((L:ℝ)+1)*R^(15*n))^a := by gcongr
    _=((C*3^a:ℕ):ℝ)*((L:ℝ)+1)^a*R^(15*n*a) := by push_cast;rw [mul_pow,mul_pow,←pow_mul];ring

end MostLikelyDelaunay.ComplementsAdditive
