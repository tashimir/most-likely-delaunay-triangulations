-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Grid

namespace MostLikelyDelaunay.Enumeration
open MeasureTheory ProbabilityTheory Grid Reduction Planar

def rows {s : ℕ} (c : Centres s) (v : Columns s) (q : ℕ) :=
  List.ofFn (fun i : Fin (q^SeedDim s) => cell c v q (finFunctionFinEquiv.symm i))

def winner {s : ℕ} (c : Centres s) (v : Columns s) (q : ℕ) :=
  EmpiricalSelection.validMode (rows c v q) (backup s)

theorem row_count {s : ℕ} (c : Centres s) (v : Columns s) (q : ℕ) :
    (rows c v q).length=q^(2*(s+1)) := by simp [rows,SeedDim,show 2*s+1+1=2*(s+1) by omega]

theorem winner_valid {s : ℕ} (c : Centres s) (v : Columns s) (q : ℕ) :
    Fallback.Valid (winner c v q) := by
  rw [winner,backup_eq]
  apply Fallback.valid_selected
  intro t ht
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp ht
  exact Fallback.valid_observed _ (by rw [←RationalOutput.correct]; exact hi)

private theorem count_rows {A : Type*} [BEq A] [LawfulBEq A] [DecidableEq A] (t : A) {k : ℕ} (f : Fin k → A) :
    (List.ofFn f).count t = ∑ i, if f i=t then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih]
    by_cases same : f 0=t
    · simp [same,Nat.add_comm]
    · simp [same]

theorem frequency {s q : ℕ} (c : Centres s) (v : Columns s) (hq : 2≤q)
    (t : Option (Faces (s+1))) :
    (Law s).real {x | cell c v q (fun i => NormalBins.bin q (by omega) (x i))=t} =
      ((rows c v q).count t:ℝ) / (q:ℝ)^SeedDim s := by
  classical
  let I := Fin (q^SeedDim s)
  let e : (Fin (SeedDim s) → Fin q) ≃ I := finFunctionFinEquiv
  let bin := NormalBins.bin q (by omega)
  let index (x : Fin (SeedDim s) → ℝ) := e (fun i => bin (x i))
  let f (j : I) := cell c v q (e.symm j)
  let S := Finset.univ.filter (fun j => f j=t)
  have fibre (j : I) : index ⁻¹' {j} = Set.univ.pi (fun i => bin ⁻¹' {e.symm j i}) := by
    ext x
    change e (fun i => bin (x i))=j ↔ ∀ i ∈ Set.univ, bin (x i)=e.symm j i
    rw [←e.eq_symm_apply]
    simp [funext_iff]
  have hm (j : I) : MeasurableSet (index ⁻¹' {j}) := by
    rw [fibre]
    exact MeasurableSet.univ_pi (fun i => NormalBins.measurable _ _ (measurableSet_singleton _))
  have atom (j : I) : (Law s).real (index ⁻¹' {j}) = 1/(q:ℝ)^SeedDim s := by
    rw [fibre,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
    have one (i) : (gaussianReal 0 1).real (bin ⁻¹' {e.symm j i}) = 1/(q:ℝ) :=
      NormalBins.uniform q _ _
    simp only [←measureReal_def,one,Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_pow,one_pow]
  have event : {x | cell c v q (fun i => bin (x i))=t} = index ⁻¹' (S:Set I) := by
    ext x
    simp [S,index,f]
  rw [event,←sum_measureReal_preimage_singleton S (fun j _=>hm j)]
  simp only [atom,Finset.sum_const,nsmul_eq_mul]
  have count : (rows c v q).count t = S.card := by
    change (List.ofFn f).count t = S.card
    rw [count_rows t f,Finset.sum_boole]
    rfl
  rw [count]
  ring

theorem additive {s q : ℕ} (c : Centres s) (v : Columns s) (hq : 2≤q) (target : Faces (s+1)) :
    let p := GaussianBins.probability (original c v)
    p target - 2*((s+1:ℕ):ℝ)^4/q ≤ p (winner c v q) := by
  let p := GaussianBins.probability (original c v)
  let f := fun t => ((rows c v q).count (some t):ℝ)/(q:ℝ)^SeedDim s
  have error (t : Faces (s+1)) : |p t - f t| ≤ ((s+1:ℕ):ℝ)^4/q := by
    have h := grid_error c v hq {some t}
    change |p t - _| ≤ _ at h
    dsimp only [f]
    rw [←frequency c v hq (some t)]
    exact h
  have best : f target ≤ f (winner c v q) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast EmpiricalSelection.valid_maximizes (rows c v q) (backup s) target
  have a := (abs_le.mp (error target)).2
  have b := (abs_le.mp (error (winner c v q))).1
  dsimp only
  change p target - _ ≤ p _
  rw [mul_div_assoc]
  linarith only [a,b,best]

def bins (n : ℕ) (ε : ℚ) := ⌈2*(n:ℚ)^4/ε⌉₊

theorem deterministic {s : ℕ} (c : Centres s) (v : Columns s) {ε : ℚ} (he : 0<ε) (hs : ε≤1) :
    let q := bins (s+1) ε
    let p := GaussianBins.probability (original c v)
    Fallback.Valid (winner c v q) ∧ (rows c v q).length=q^(2*(s+1)) ∧
      TypeMaximum.optimum p-(ε:ℝ) ≤ p (winner c v q) := by
  dsimp only
  let n := s+1
  let q := bins n ε
  have room : 2*(n:ℚ)^4 ≤ q*ε := (div_le_iff₀ he).1 (Nat.le_ceil _)
  have hn : (1:ℚ)≤n := by exact_mod_cast (Nat.succ_pos s)
  have hq : 2≤q := by
    have h1 := mul_le_mul_of_nonneg_left hs (show (0:ℚ)≤q by positivity)
    have h2 := one_le_pow₀ hn (n:=4)
    exact_mod_cast (show (2:ℚ)≤q by linarith)
  let p := GaussianBins.probability (original c v)
  obtain ⟨t,_,hit⟩ := (TypeMaximum.types n).exists_mem_eq_sup' (TypeMaximum.nonempty_types _) p
  refine ⟨winner_valid c v q,row_count c v q,?_⟩
  change TypeMaximum.optimum p - (ε:ℝ) ≤ p (winner c v q)
  rw [show TypeMaximum.optimum p=p t from hit]
  have h := additive c v hq t
  change p t - 2*(n:ℝ)^4/q ≤ p (winner c v q) at h
  have er : 2*(n:ℝ)^4/q ≤ (ε:ℝ) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<q)).2
    rw [mul_comm (ε:ℝ)]
    exact_mod_cast room
  linarith

end MostLikelyDelaunay.Enumeration
