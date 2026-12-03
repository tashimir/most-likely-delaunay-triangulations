-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LineStable
import MostLikelyDelaunay.GridTheorem

namespace MostLikelyDelaunay.LineTheorem
open MeasureTheory ProbabilityTheory
open WordMachine TMCall LayoutCode GridTheorem SiteFractions
open LinePath LineProposition LineRandomVariables SortedGaussianPath LineSortingBits LineMachine

def routine : Routine := CellHalting.routine path.tm

def orderRoutine : Routine := CellHalting.routine order.tm

theorem order_halts : ∃ C k : ℕ, ∀ {n : ℕ} [NeZero n] (d : Fin n → ℚ),
    let w:=enc (List.ofFn d)
    Halted orderRoutine w (C*(w.length+1)^k) (enc (List.ofFn fun i=>(permutation d i).val)) := by
  obtain ⟨C,k,time⟩ := CellHalting.polynomial_steps order.tm
  refine ⟨C,k,fun {n} _ d=>?_⟩
  obtain ⟨m,z,le,run,halt,out⟩ := time (enc (List.ofFn d)) []
  exact ⟨m,z,by simpa using le,run,halt,
    out.trans ((order.run _).trans (congrArg enc (LineStable.order_eq d)))⟩

theorem path_halts : ∃ C k : ℕ, ∀ {n : ℕ} [NeZero n] (d : Fin n → ℚ),
    let w:=enc (List.ofFn d)
    Halted routine w (C*(w.length+1)^k) (enc (edgeRows (permutation d))) := by
  obtain ⟨C,k,time⟩ := CellHalting.polynomial_steps path.tm
  refine ⟨C,k,fun {n} _ d=>?_⟩
  obtain ⟨m,z,le,run,halt,out⟩ := time (enc (List.ofFn d)) []
  exact ⟨m,z,by simpa using le,run,halt,
    out.trans ((path.run _).trans (congrArg enc (LineStable.path_eq d)))⟩

private theorem bits_height (q : ℚ) {m : ℕ} (h : m≤RationalClearance.height q) :
    m.bits.length≤FaceCost.width q := by
  rw [Nat.size_eq_bits_len]
  exact (Nat.size_le_size h).trans (Nat.size_le.mpr Nat.lt_log2_self)

theorem rational_size (q : ℚ) : (enc q).length≤5*FaceCost.width q+3 := by
  have a := bits_height q (m:=q.num.natAbs) (le_max_left _ _)
  have b := bits_height q (m:=q.den) (le_max_right _ _)
  have e : (enc q).length=2*(2*(SiteRead.fraction q).1.1.n.bits.length+1+
      (SiteRead.fraction q).1.2.n.bits.length)+1+(SiteRead.fraction q).2.n.bits.length := by
    change (CompilePair.pairWord (CompilePair.pairWord _ _) _).length=_
    rw [PackedBase.pair_size,PackedBase.pair_size]
    rfl
  rw [e]
  by_cases h : q.num<0 <;> simp [SiteRead.fraction,h] <;> omega

private theorem pack_size (xs : List ℚ) :
    (enc xs).length≤10*(xs.map FaceCost.width).sum+7*xs.length := by
  induction xs with
  | nil => simp [enc,CompileLists.pack]
  | cons q qs ih =>
    change (CompileLists.pack enc (q::qs)).length≤_
    rw [PackedBase.record_size]
    have r := rational_size q
    change (CompileLists.pack enc qs).length≤_ at ih
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem input_size {n : ℕ} (d : Fin n → ℚ) : (enc (List.ofFn d)).length≤10*meansWidth d := by
  have h := pack_size (List.ofFn d)
  rw [List.map_ofFn,List.length_ofFn] at h
  unfold meansWidth
  change _≤10*((List.ofFn fun i=>FaceCost.width (d i)).sum+n+1)
  exact h.trans (by simp only [Function.comp_def]; omega)

theorem path_halts_width : ∃ C k : ℕ, ∀ {n : ℕ} [NeZero n] (d : Fin n → ℚ),
    Halted routine (enc (List.ofFn d)) (C*(meansWidth d+1)^k) (enc (edgeRows (permutation d))) := by
  obtain ⟨C,k,halts⟩ := path_halts
  refine ⟨C*10^k,k,fun {n} _ d=>?_⟩
  obtain ⟨m,z,le,rest⟩ := halts d
  refine ⟨m,z,le.trans ?_,rest⟩
  have w := input_size d
  calc C*((enc (List.ofFn d)).length+1)^k≤C*(10*(meansWidth d+1))^k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
    _ = C*10^k*(meansWidth d+1)^k := by rw [mul_pow,Nat.mul_assoc]

private theorem half_mode {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (ρ : ι)
    (h : ∀ π, f π/2≤f ρ) : (Finset.univ.sup' Finset.univ_nonempty f)/2≤f ρ := by
  have top := Finset.sup'_le Finset.univ_nonempty f (a:=2*f ρ) (fun π _=>by have := h π; linarith)
  linarith

private theorem exact_mode {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (ρ : ι)
    (h : ∀ π, f π≤f ρ) : f ρ=Finset.univ.sup' Finset.univ_nonempty f :=
  le_antisymm (Finset.le_sup' f (Finset.mem_univ ρ)) (Finset.sup'_le _ f (fun π _=>h π))

theorem sorted_means_half_approximation : ∃ C k : ℕ, ∀ {n : ℕ} [NeZero n] (d : Fin n → ℚ),
    let w:=enc (List.ofFn d)
    let ρ:=permutation d
    let m:=fun i=>(d i:ℝ)
    Halted routine w (C*(w.length+1)^k) (enc (edgeRows ρ)) ∧ w.length≤10*meansWidth d ∧
    Monotone (d ∘ ρ) ∧ (solve (records d)).2≤n*(n.log2+1) ∧
    (2≤n → ∀ v : NNReal, v≠0 →
      let pstar:=Finset.univ.sup' Finset.univ_nonempty (fun π=>probability m v π)
      pstar/2≤probability m v ρ ∧ (n=4 → probability m v ρ=pstar) ∧
      (∀ a, SymmetricAt m a → probability m v ρ=pstar)) := by
  obtain ⟨C,k,halts⟩ := path_halts
  refine ⟨C,k,fun {n} _ d=>?_⟩
  dsimp only
  refine ⟨halts d,input_size d,monotone d,comparisons d,fun hn v hv=>?_⟩
  obtain ⟨half,symm,_⟩ := RationalGaussianPath.guarantees hn d hv
  refine ⟨half_mode _ _ half,fun four=>?_,fun a h=>exact_mode _ _ (symm a h)⟩
  subst four
  exact exact_mode _ _ (RationalGaussianPath.exact_four d hv)

theorem sorted_means_half_approximation_sites : ∃ C k : ℕ, ∀ {n : ℕ} [NeZero n] (d : Fin n → ℚ),
    let w:=enc (List.ofFn d)
    ∃ out : List (ℕ × ℕ), Halted routine w (C*(w.length+1)^k) (enc out) ∧
      out=edgeRows (permutation d) ∧ w.length≤10*meansWidth d ∧
      (solve (records d)).2≤n*(n.log2+1) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Fin n → Ω → ℝ) (v : NNReal),
        2≤n → v≠0 → (∀ i, HasLaw (X i) (gaussianReal (d i) v) P) → iIndepFun X P →
        let p:=fun e : List (ℕ × ℕ)=>P.real {ω | hasEdges e (fun i=>X i ω)}
        let pstar:=Finset.univ.sup' Finset.univ_nonempty (fun π : Equiv.Perm (Fin n)=>p (edgeRows π))
        pstar/2≤p out ∧ (n=4 → p out=pstar) ∧
        (∀ a, SymmetricAt (fun i=>(d i:ℝ)) a → p out=pstar) := by
  obtain ⟨C,k,halts⟩ := path_halts
  refine ⟨C,k,fun {n} _ d=>?_⟩
  dsimp only
  refine ⟨_,halts d,rfl,input_size d,comparisons d,fun {Ω} _ P X v hn hv laws ind=>?_⟩
  have same : P.real {ω | hasEdges (edgeRows (permutation d)) (fun i=>X i ω)}=
      outputProbability (P:=P) X d := by
    unfold outputProbability
    rw [written_edges]
  let f:=fun π : Equiv.Perm (Fin n)=>P.real {ω | hasEdges (edgeRows π) (fun i=>X i ω)}
  have bound {g : Equiv.Perm (Fin n) → ℝ} (h : ∀ π, g π≤outputProbability (P:=P) X d) :
      ∀ π, g π≤f (permutation d) := fun π=>(h π).trans same.ge
  refine ⟨half_mode f _ (bound (fun π=>approximation hn X d hv laws ind π)),fun four=>?_,
    fun a h=>exact_mode f _ (bound (fun π=>symmetric_exact hn X d hv laws ind h π))⟩
  subst four
  exact exact_mode f _ (bound (fun π=>four_exact X d hv laws ind π))

end MostLikelyDelaunay.LineTheorem
