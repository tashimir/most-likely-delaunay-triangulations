-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.TypeClassifier
import MostLikelyDelaunay.EmpiricalSelection

namespace MostLikelyDelaunay.Fallback
open IncirclePolynomial StabilityFaces StabilityGeneric Reduction

noncomputable def curve (a : ℝ) : Point := (a,a^2)
noncomputable def x {n : ℕ} (a : Fin n) : ℝ := (a.val:ℝ)+1
noncomputable def sites (n : ℕ) (a : Fin n) := curve (x a)
noncomputable def faces (n : ℕ) := LocalFaces.labelledTriangles (sites n) Finset.univ

theorem area_curve (a b c : ℝ) :
    orient (curve a) (curve b) (curve c)=(b-a)*(c-a)*(c-b) := by
  simp only [curve,orient];ring

theorem incircle_curve (a b c d : ℝ) :
    incircle (curve a) (curve b) (curve c) (curve d)=
    -((b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c)*(a+b+c+d)) := by
  simp only [incircle,orient,curve,normSq];ring

private theorem sep {n : ℕ} {a b : Fin n} (h : a≠b) : x b-x a≠0 := by
  intro z
  apply h
  apply Fin.ext
  apply Nat.cast_injective (R:=ℝ)
  unfold x at z
  linarith

theorem generic (n : ℕ) : NoCollinear (sites n) ∧ NoCocircular (sites n) := by
  constructor
  · intro a b c ab ac bc
    unfold area sites
    rw [area_curve]
    exact mul_ne_zero (mul_ne_zero (sep ab) (sep ac)) (sep bc)
  · intro a b c d ab ac ad bc bd cd
    unfold test sites
    rw [incircle_curve]
    have xp (k : Fin n) : 0<x k := by unfold x;positivity
    have pos : 0<x a+x b+x c+x d := by linarith only [xp a,xp b,xp c,xp d]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (sep ab) (sep ac)) (sep ad)) (sep bc)) (sep bd)) (sep cd)) pos.ne')

def Valid {n : ℕ} (f : Faces n) : Prop := ∃ p : Sites (Fin n),
    NoCollinear p ∧ NoCocircular p ∧ f=LocalFaces.labelledTriangles p Finset.univ

theorem valid_fallback (n : ℕ) : Valid (faces n) :=
  ⟨sites n,(generic n).1,(generic n).2,rfl⟩

theorem valid_observed {n : ℕ} (p : Sites (Fin n)) {f : Faces n}
    (h : TypeClassifier.classify p=some f) : Valid f := by
  classical
  rw [TypeClassifier.geometric] at h
  split at h
  · rename_i g;exact ⟨p,g.1,g.2,(Option.some.inj h).symm⟩
  · contradiction

private theorem choose_closed {T : Type*} (ok : T→Prop) (score : T→ℕ) (c : T)
    (ys : List T) (hc : ok c) (h : ∀ t∈ys,ok t) : ok (EmpiricalSelection.choose score c ys) := by
  induction ys generalizing c with
  | nil=>exact hc
  | cons a ys ih=>
    apply ih
    · split <;> first | exact hc | exact h a (by simp)
    · intro t hit;exact h t (List.mem_cons_of_mem _ hit)

theorem valid_selected {n : ℕ} (xs : List (Option (Faces n))) (h : ∀ t,some t∈xs→Valid t) :
    Valid (EmpiricalSelection.validMode xs (faces n)) := by
  apply choose_closed _ _ _ _ (valid_fallback n)
  intro t hit
  obtain ⟨u,mem,eqn⟩:=List.mem_filterMap.mp hit
  change u=some t at eqn
  exact h t (eqn ▸ mem)

end MostLikelyDelaunay.Fallback
