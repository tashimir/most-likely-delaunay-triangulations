-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.QuantileCoupling

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.QuantileProduct

variable {d q : ℕ} {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]

def roundPrefix (rnd : ℝ → ℝ) (k : ℕ) (x : Fin (d+1) → ℝ) (i : Fin (d+1)) :=
  if i.val < k then rnd (x i) else x i

def insert (i : Fin (d+1)) (u : ℝ) (y : Fin d → ℝ) : Fin (d+1) → ℝ :=
  i.insertNth (α:=fun _ => ℝ) u y

private theorem roundPrefix_pair (rnd : ℝ → ℝ) (i : Fin (d+1)) (u : ℝ) (y : Fin d → ℝ) :
    let w := fun j => if (i.succAbove j).val < i.val then rnd (y j) else y j
    roundPrefix rnd i.val (insert i u y)=insert i u w ∧
    roundPrefix rnd (i.val+1) (insert i u y)=insert i (rnd u) w := by
  dsimp only
  constructor <;> funext j
  · rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k,rfl⟩ <;> simp [insert,roundPrefix]
  · rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k,rfl⟩
    · simp [insert,roundPrefix]
    · have neq : (i.succAbove k).val≠i.val := fun h => Fin.succAbove_ne i k (Fin.ext h)
      have eqn : (i.succAbove k).val < i.val+1 ↔ (i.succAbove k).val < i.val := by omega
      simp [insert,roundPrefix,eqn]

theorem product_step (μ : Measure ℝ) [IsProbabilityMeasure μ] (out : (Fin (d+1) → ℝ) → T)
    (mout : Measurable out) (rnd : ℝ → ℝ) (mr : Measurable rnd) (i : Fin (d+1))
    {b : ℝ} (hb : 0≤b) (fiber : ∀ y : Fin d → ℝ,
      μ.real {u | out (insert i u y) ≠ out (insert i (rnd u) y)}≤b) :
    (Measure.pi (fun _ : Fin (d+1) => μ)).real
      {x | out (roundPrefix rnd i.val x)≠out (roundPrefix rnd (i.val+1) x)}≤b := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i
  let A := {x | out (roundPrefix rnd i.val x) ≠ out (roundPrefix rnd (i.val+1) x)}
  have hm (k : ℕ) : Measurable (roundPrefix (d:=d) rnd k) := by
    apply Measurable.of_eval; intro j
    by_cases small : j.val < k
    · simpa only [roundPrefix,small,ite_true,Function.comp_def] using mr.comp (measurable_pi_apply (X:=fun _ : Fin (d+1) => ℝ) j)
    · simpa [roundPrefix,small] using measurable_pi_apply (X:=fun _ : Fin (d+1) => ℝ) j
  have mA : MeasurableSet A := (measurableSet_eq_fun (mout.comp (hm _)) (mout.comp (hm _))).compl
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => μ) i).symm e
  have transfer := mp.measure_preimage mA.nullMeasurableSet
  have step := QuantileCoupling.conditional_step μ (Measure.pi (fun _ : Fin d => μ))
    (e.symm ⁻¹' A) (e.symm.measurable mA) hb (by
      intro y
      let w := fun j => if (i.succAbove j).val < i.val then rnd (y j) else y j
      have vals (u : ℝ) : e.symm (u,y)=insert i u y := rfl
      have events : ((fun u => (u,y)) ⁻¹' (e.symm ⁻¹' A))=
          {u | out (insert i u w)≠out (insert i (rnd u) w)} := by
        ext u
        change (out (roundPrefix rnd i.val (e.symm (u,y)))≠out (roundPrefix rnd (i.val+1) (e.symm (u,y)))) ↔ _
        rw [vals,(roundPrefix_pair rnd i u y).1,(roundPrefix_pair rnd i u y).2]
        rfl
      rw [events]; exact fiber w)
  simpa only [measureReal_def,transfer] using step

theorem all_events (μ : Measure ℝ) [IsProbabilityMeasure μ] (out : (Fin (d+1) → ℝ) → T)
    (mout : Measurable out) (bin : ℝ → Fin q) (mono : Monotone bin)
    (rep : Fin q → ℝ) (inside : ∀ j, bin (rep j)=j)
    (mr : Measurable (rep ∘ bin)) (uniform : ∀ j, μ.real {x | bin x=j}≤1/(q:ℝ))
    (K : ℕ) (critical : ∀ (i : Fin (d+1)) (y : Fin d → ℝ), ∃ R : Finset ℝ, R.card≤K ∧
      ∀ u, out (insert i u y)≠out (insert i (rep (bin u)) y) → ∃ z∈R,z∈Set.uIcc u (rep (bin u)))
    (E : Set T) :
    let ρ := Measure.pi (fun _ : Fin (d+1) => μ)
    |ρ.real (out ⁻¹' E)-ρ.real {x | out (fun i => rep (bin (x i)))∈E}|≤((d+1:ℕ):ℝ)*K/q := by
  let ρ := Measure.pi (fun _ : Fin (d+1) => μ)
  let F := fun k x => out (roundPrefix (rep ∘ bin) k x)
  have hstep (i : Fin (d+1)) : ρ.real {x | F i.val x≠F (i.val+1) x}≤K/(q:ℝ) := by
    apply product_step μ out mout _ mr i (by positivity)
    intro y
    obtain ⟨R,card,change⟩ := critical i y
    exact (QuantileCoupling.scalar_change μ bin mono rep inside uniform (fun u => out (insert i u y)) R change).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity))
  have err := (QuantileCoupling.event_difference ρ (F 0) (F (d+1)) E).trans
    (QuantileCoupling.hybrid ρ F _ (d+1) (fun i hi => hstep ⟨i,hi⟩))
  have start (x : Fin (d+1) → ℝ) : roundPrefix (rep ∘ bin) 0 x=x := by funext j; simp [roundPrefix]
  have stop (x : Fin (d+1) → ℝ) : roundPrefix (rep ∘ bin) (d+1) x=fun i => rep (bin (x i)) := by
    funext j; simp [roundPrefix,j.isLt]
  dsimp only
  rw [mul_div_assoc]
  simp only [F,start,stop] at err
  exact err

end MostLikelyDelaunay.QuantileProduct
