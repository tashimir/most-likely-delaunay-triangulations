-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.AffineInputs
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace MostLikelyDelaunay.GenericInputMap
open IncirclePolynomial

def det (u v : Point) := u.1*v.2-u.2*v.1

def mix (u v : Point) (a b : ℝ) : ℂ := ⟨a*u.1+b*v.1,a*u.2+b*v.2⟩

noncomputable def first (u v : Point) (z : ℂ) := (z.re*v.2-z.im*v.1)/(det u v)
noncomputable def second (u v : Point) (z : ℂ) := (u.1*z.im-u.2*z.re)/(det u v)

private theorem recover (u v : Point) (h : det u v ≠ 0) (a b : ℝ) :
    first u v (mix u v a b)=a ∧ second u v (mix u v a b)=b := by
  constructor <;> (apply (div_eq_iff h).2; unfold mix det; dsimp; ring)

private theorem compose (u v : Point) (h : det u v ≠ 0) (z : ℂ) :
    mix u v (first u v z) (second u v z)=z := by
  apply Complex.ext <;> (unfold mix first second; dsimp; field_simp; unfold det; ring)

noncomputable def equiv {m n : ℕ} (e : Fin m ≃ Fin n × Fin 2) (v : Fin n→Fin 2→Point)
    (h : ∀ i, det (v i 0) (v i 1)≠0) : (Fin m→ℝ) ≃ₗ[ℝ] (Fin n→ℂ) where
  toFun x i := mix (v i 0) (v i 1) (x (e.symm (i,0))) (x (e.symm (i,1)))
  invFun z i := if (e i).2=0 then first (v (e i).1 0) (v (e i).1 1) (z (e i).1)
    else second (v (e i).1 0) (v (e i).1 1) (z (e i).1)
  left_inv x := by
    funext i
    obtain ⟨⟨j,k⟩,rfl⟩:=e.symm.surjective i
    simp only [e.apply_symm_apply]
    have hrec:=recover _ _ (h j) (x (e.symm (j,0))) (x (e.symm (j,1)))
    fin_cases k <;> simp_all
  right_inv z := by
    funext j
    simp only [e.apply_symm_apply,ite_true,Fin.isValue]
    simpa using compose _ _ (h j) (z j)
  map_add' x y := by
    funext j
    apply Complex.ext <;> (simp [mix];ring)
  map_smul' r x := by
    funext j
    apply Complex.ext <;> (simp [mix];ring)

end MostLikelyDelaunay.GenericInputMap
