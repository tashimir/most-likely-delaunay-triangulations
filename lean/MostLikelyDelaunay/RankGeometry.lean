-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankPermutations
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

namespace MostLikelyDelaunay.RankGeometry

open RankPermutations
abbrev Point := ℝ × ℝ

def others {n : ℕ} (p : Fin n→Point) (i : Fin n) := p '' {j|j≠i}
def ConvexPosition {n : ℕ} (p : Fin n→Point) := ∀ i, p i ∉ convexHull ℝ (others p i)

private theorem linear_eval (f : StrongDual ℝ Point) (x : Point) :
    f x=f (1,0)*x.1+f (0,1)*x.2 := by
  have e:x=x.1 • (1,0)+x.2 • (0,1) :=by ext <;> simp
  calc f x=f (x.1 • (1,0)+x.2 • (0,1)) := congrArg f e
       _ = f (1,0)*x.1+f (0,1)*x.2 :=by rw [map_add,map_smul,map_smul]; simp only [smul_eq_mul];ring

theorem expose {n : ℕ} (p : Fin n→Point) (hp : ConvexPosition p) (i : Fin n) :
    ∃ a b : ℝ, ∀ j, j≠i →
      a*(p j).1+b*(p j).2<a*(p i).1+b*(p i).2 := by
  have fin : (others p i).Finite := (Set.toFinite _).image p
  obtain ⟨f,u,lo,hi⟩:=geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (fin.isClosed_convexHull ℝ) (hp i)
  refine ⟨f (1,0),f (0,1),fun j hj=>?_⟩
  rw [←linear_eval,←linear_eval]
  exact (lo _ (subset_convexHull ℝ _ ⟨j,hj,rfl⟩)).trans hi

private theorem sign_nonneg {x : ℝ} (h : decide (0≤x)=true) : 0≤x := of_decide_eq_true h
private theorem sign_nonpos {x : ℝ} (h : decide (0≤x)=false) : x≤0 := (lt_of_not_ge (of_decide_eq_false h)).le

theorem four_runs {n : ℕ} (p : Fin n→Point) (hp : ConvexPosition p)
    (xsorted : StrictMono (fun i=>(p i).1)) (σ : Equiv.Perm (Fin n))
    (yrank : ∀ i j,σ i<σ j ↔ (p i).2<(p j).2) : ∃ c : Colouring n,Runs c σ := by
  classical
  choose a b best using expose p hp
  let c (i : Fin n) : Colour := (decide (0≤a i),decide (0≤b i))
  refine ⟨c,?_⟩
  rintro ⟨sx,sy⟩ u v huv
  let i:=u.val
  let j:=v.val
  have ij:i<j:=huv
  have xij:=xsorted ij
  change (p i).1<(p j).1 at xij
  have sxI : decide (0≤a i)=sx := congrArg Prod.fst u.property
  have sxJ : decide (0≤a j)=sx := congrArg Prod.fst v.property
  have syI : decide (0≤b i)=sy := congrArg Prod.snd u.property
  have syJ : decide (0≤b j)=sy := congrArg Prod.snd v.property
  have atI:=best i j ij.ne'
  have atJ:=best j i ij.ne
  cases sx <;> cases sy
  · change (σ i).rev < (σ j).rev
    apply Fin.rev_lt_rev.mpr
    apply (yrank j i).2
    by_contra! bad
    nlinarith only [atJ,mul_nonpos_of_nonpos_of_nonneg (sign_nonpos sxJ) (sub_nonneg.mpr xij.le),
      mul_nonpos_of_nonpos_of_nonneg (sign_nonpos syJ) (sub_nonneg.mpr bad)]
  · change σ i<σ j
    apply (yrank i j).2
    by_contra! bad
    nlinarith only [atJ,mul_nonpos_of_nonpos_of_nonneg (sign_nonpos sxJ) (sub_nonneg.mpr xij.le),
      mul_nonpos_of_nonneg_of_nonpos (sign_nonneg syJ) (sub_nonpos.mpr bad)]
  · change σ i<σ j
    apply (yrank i j).2
    by_contra! bad
    nlinarith only [atI,mul_nonneg (sign_nonneg sxI) (sub_nonneg.mpr xij.le),
      mul_nonneg_of_nonpos_of_nonpos (sign_nonpos syI) (sub_nonpos.mpr bad)]
  · change (σ i).rev < (σ j).rev
    apply Fin.rev_lt_rev.mpr
    apply (yrank j i).2
    by_contra! bad
    nlinarith only [atI,mul_nonneg (sign_nonneg sxI) (sub_nonneg.mpr xij.le),
      mul_nonneg (sign_nonneg syI) (sub_nonneg.mpr bad)]

end MostLikelyDelaunay.RankGeometry
