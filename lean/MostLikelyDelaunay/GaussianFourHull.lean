-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.GaussianFourSites
import Mathlib.Analysis.Convex.Combination

namespace MostLikelyDelaunay.GaussianFourHull
open GaussianFourGeometry GaussianFourSites IncirclePolynomial
open StabilityFaces StabilityGeneric
noncomputable section

def onHull (p : Sites (Fin 4)) (i : Fin 4) := p i ∉ convexHull ℝ (p '' {j | j≠i})

private theorem sums (p : Sites (Fin 4)) :
    (∑ i,weight p i)=0 ∧ (∑ i,weight p i • p i)=0 := by
  constructor
  · simp only [weight,←Finset.sum_mul]
    rw [show ∑ i,cofactor p i=0 by
      simpa [cofactor,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] using cofactor_sum (p 0) (p 1) (p 2) (p 3),zero_mul]
  · have h : ∑ i,cofactor p i • p i=0 := by
      simpa [cofactor,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] using cofactor_point (p 0) (p 1) (p 2) (p 3)
    simp [weight,mul_comm _ (test p 0 1 2 3),mul_smul,←Finset.smul_sum,h]

private theorem inside {p : Sites (Fin 4)} {i : Fin 4} (w : weight p i ≠ 0)
    (other : ∀ j,j≠i → weight p j*weight p i ≤ 0) : ¬onHull p i := by
  let D := Finset.univ.erase i
  let k := -(weight p i)⁻¹
  have scalar : k*weight p i =  -1 := by simp [k,w]
  have s := sums p
  have hp : (∑ j∈D,weight p j)+weight p i=0 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans s.1
  have hv : (∑ j∈D,weight p j • p j)+weight p i • p i=0 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans s.2
  have total : ∑ j∈D,k*weight p j=1 := by
    rw [←Finset.mul_sum,eq_neg_of_add_eq_zero_left hp,mul_neg,scalar];norm_num
  have avg : ∑ j∈D,(k*weight p j) • p j=p i := by
    calc _ = k • (∑ j∈D,weight p j • p j) := by rw [Finset.smul_sum];simp only [mul_smul]
         _ = p i := by rw [eq_neg_of_add_eq_zero_left hv,smul_neg,←mul_smul,scalar,neg_one_smul,neg_neg]
  apply not_not.mpr
  rw [←avg]
  refine (convex_convexHull ℝ _).sum_mem ?_ total ?_
  · intro j hj
    have sign := other j (Finset.mem_erase.mp hj).1
    change 0≤ -(weight p i)⁻¹*weight p j
    rcases lt_or_gt_of_ne w with hi|hi
    · have hj : 0 ≤ weight p j := by by_contra! bad;exact sign.not_gt (mul_pos_of_neg_of_neg bad hi)
      exact mul_nonneg (neg_nonneg.mpr (inv_nonpos.mpr hi.le)) hj
    · have hj : weight p j ≤ 0 := by by_contra! bad;exact sign.not_gt (mul_pos bad hi)
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hi.le)) hj
  · intro j hj
    exact subset_convexHull ℝ _ ⟨j,(Finset.mem_erase.mp hj).1,rfl⟩

private theorem halfplane (a b : Point) (s : ℝ) : Convex ℝ {z | 0≤s*orient a b z} := by
  intro x hx y hy t u ht hu norm
  change 0 ≤ s*orient a b x at hx
  change 0 ≤ s*orient a b y at hy
  change 0 ≤ s*orient a b (t • x+u • y)
  have linear : orient a b (t • x+u • y)=t*orient a b x+u*orient a b y := by
    unfold orient
    simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
    linear_combination ((b.1-a.1)*a.2-(b.2-a.2)*a.1)*norm
  rw [linear,show s*(t*orient a b x+u*orient a b y)=t*(s*orient a b x)+u*(s*orient a b y) by ring]
  exact add_nonneg (mul_nonneg ht hx) (mul_nonneg hu hy)

private theorem diagonal (p : Sites (Fin 4)) (i j : Fin 4) (ne : i ≠ j) :
    ∃ k l : Fin 4,(∀ m : Fin 4,m=i ∨ m=j ∨ m=k ∨ m=l) ∧
      area p k l i*area p k l j=-(cofactor p i*cofactor p j) := by
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | skip
  · refine ⟨2,3,by decide,?_⟩
    simp [cofactor,orient];ring
  · refine ⟨1,3,by decide,?_⟩
    simp [cofactor,orient];ring
  · refine ⟨1,2,by decide,?_⟩
    simp [cofactor,orient];ring
  · refine ⟨2,3,by decide,?_⟩
    simp [cofactor,orient];ring
  · refine ⟨0,3,by decide,?_⟩
    simp [cofactor,orient];ring
  · refine ⟨0,2,by decide,?_⟩
    simp [cofactor,orient];ring
  · refine ⟨1,3,by decide,?_⟩
    simp [cofactor,orient];ring
  · refine ⟨0,3,by decide,?_⟩
    simp [cofactor,orient];ring
  · refine ⟨0,1,by decide,?_⟩
    simp [cofactor,orient];ring
  · refine ⟨1,2,by decide,?_⟩
    simp [cofactor,orient];ring
  · refine ⟨0,2,by decide,?_⟩
    simp [cofactor,orient];ring
  · refine ⟨0,1,by decide,?_⟩
    simp [cofactor,orient];ring

private theorem outside {p : Sites (Fin 4)} {i j : Fin 4} (ne : i≠j)
    (same : 0<weight p i*weight p j) : onHull p i := by
  obtain ⟨k,l,all,id⟩ := diagonal p i j ne
  have positive : 0<cofactor p i*cofactor p j := by
    have rewrite : weight p i*weight p j=(cofactor p i*cofactor p j)*(test p 0 1 2 3)^2 := by unfold weight;ring
    rw [rewrite] at same
    exact pos_of_mul_pos_left same (sq_nonneg _)
  have dis : area p k l j*area p k l i<0 := by rw [mul_comm,id,neg_lt_zero];exact positive
  let H := {z | 0 ≤ area p k l j*orient (p k) (p l) z}
  have contains : p '' {m | m≠i} ⊆ H := by
    rintro _ ⟨m,hm,rfl⟩
    rcases all m with rfl|rfl|rfl|rfl
    · exact (hm rfl).elim
    · exact mul_self_nonneg (area p k l m)
    · simp [H,orient]
    · simp [H,orient,mul_comm]
  exact fun h => (not_lt_of_ge (convexHull_min contains (halfplane _ _ _) h)) dis

theorem vertex_iff {p : Sites (Fin 4)} (a : NoCollinear p) (b : NoCocircular p) (i : Fin 4) :
    onHull p i ↔ ∃ j : Fin 4,j≠i ∧ (j∈mask p ↔ i∈mask p) := by
  have signs (j : Fin 4) : (j∈mask p ↔ i∈mask p) ↔ 0<weight p i*weight p j := by
    simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and,mul_pos_iff]
    have hi := nz a b i
    have hj := nz a b j
    grind
  simp only [signs]
  constructor
  · intro isVertex
    by_contra! h
    exact (inside (nz a b i) (fun j ne => by rw [mul_comm];exact h j ne)) isVertex
  · rintro ⟨j,ne,prod⟩
    exact outside ne.symm prod

def vertices (p : Sites (Fin 4)) : Finset (Fin 4) := by classical exact Finset.univ.filter (onHull p)

theorem hull_size {p : Sites (Fin 4)} (a : NoCollinear p) (b : NoCocircular p) :
    (vertices p).card = if (mask p).card=2 then 4 else 3 := by
  have finiteCheck : ∀ S : Finset (Fin 4),S.card=2 ∨ S.card=3 →
      (Finset.univ.filter fun i : Fin 4 => ∃ j : Fin 4,j≠i ∧ (j∈S ↔ i∈S)).card =
        if S.card=2 then 4 else 3 := by decide +kernel
  have same : vertices p = (Finset.univ.filter fun i : Fin 4 => ∃ j : Fin 4,j≠i ∧ (j∈mask p ↔ i∈mask p)) := by
    ext i;simp [vertices,vertex_iff a b]
  rw [same]
  exact finiteCheck _ (size b)

open TypeClassifier GaussianFourEvent GaussianShift GaussianFour

theorem hull_type_probability {p : Sites (Fin 4)} {T : Reduction.Faces 4}
    (g : classify p=some T) :
    let value := (base 8).real (actualEvent T)
    ((vertices p).card=4 ∧ 0.1039≤value ∧ value≤0.1124) ∨
      ((vertices p).card=3 ∧ 0.0835≤value ∧ value≤0.0920) := by
  classical
  have gen : NoCollinear p ∧ NoCocircular p := by
    by_contra bad
    simp [geometric,bad] at g
  have eqn := Option.some.inj (g.symm.trans (chosen gen.1 gen.2))
  rw [eqn,hull_size gen.1 gen.2]
  have interval := bounds (mask p) (size gen.2)
  by_cases two : (mask p).card=2 <;> simpa [two] using interval

theorem generic_centres :
    NoCollinear (fun i => GridCurves.realPoint (centres i)) ∧
    NoCocircular (fun i => GridCurves.realPoint (centres i)) := by
  classical
  by_contra bad
  have h := centre_type
  simp [geometric,bad] at h

theorem quadrilateral_types_outrank_centres :
    (vertices (fun i => GridCurves.realPoint (centres i))).card=3 ∧
    ∀ (p : Sites (Fin 4)) (T : Reduction.Faces 4), classify p=some T →
      (vertices p).card=4 →
      (base 8).real (actualEvent centreFaces)<(base 8).real (actualEvent T) := by
  have ceil := bounds ({0,1,2}:Labels) (Or.inr (by decide))
  have identifying : encode ({0,1,2}:Labels)=centreFaces := by decide +kernel
  norm_num [identifying] at ceil
  refine ⟨?_,fun p T g four => ?_⟩
  · rcases hull_type_probability centre_type with ⟨_,low,_⟩|⟨three,_⟩
    · exfalso;linarith only [low,ceil.2]
    · exact three
  · rcases hull_type_probability g with ⟨_,low,_⟩|⟨three,_⟩
    · linarith only [low,ceil.2]
    · omega

end
end MostLikelyDelaunay.GaussianFourHull
