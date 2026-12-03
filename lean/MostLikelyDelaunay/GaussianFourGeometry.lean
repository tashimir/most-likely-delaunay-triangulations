-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.GaussianFourEvent

namespace MostLikelyDelaunay.GaussianFourGeometry
open IncirclePolynomial StabilityFaces StabilityGeneric Reduction TypeClassifier
noncomputable section

def tri (i : Fin 4) : Finset (Fin 4) := Finset.univ.erase i
def encode (S : Finset (Fin 4)) : Faces 4 := S.image tri
theorem tri_injective : Function.Injective tri := by decide +kernel
theorem encode_injective : Function.Injective encode := Finset.image_injective tri_injective

def cofactor (p : Sites (Fin 4)) : Fin 4 → ℝ :=
  ![area p 1 2 3,-area p 0 2 3,area p 0 1 3,-area p 0 1 2]
def weight (p : Sites (Fin 4)) (i : Fin 4) :=
  cofactor p i * test p 0 1 2 3
def mask (p : Sites (Fin 4)) : Finset (Fin 4) := Finset.univ.filter fun i => 0<weight p i

theorem nz {p : Sites (Fin 4)} (a : NoCollinear p) (b : NoCocircular p) (i : Fin 4) : weight p i ≠ 0 := by
  apply mul_ne_zero _ (b 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  fin_cases i <;> first | exact a _ _ _ (by decide) (by decide) (by decide)
                         | exact neg_ne_zero.mpr (a _ _ _ (by decide) (by decide) (by decide))

private theorem weight_sum (p : Sites (Fin 4)) : ∑ i,weight p i=0 := by
  simp only [weight,←Finset.sum_mul]
  rw [show ∑ i,cofactor p i=0 by
    simpa [cofactor,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] using cofactor_sum (p 0) (p 1) (p 2) (p 3),zero_mul]

private theorem repeat_test (a b c : Point) :
    incircle a b c a=0 ∧ incircle a b c b=0 ∧ incircle a b c c=0 := by
  unfold incircle orient; refine ⟨?_,?_,?_⟩ <;> ring

private theorem sole (p : Sites (Fin 4)) (a b c k : Fin 4) (all : ∀ j,j=a ∨ j=b ∨ j=c ∨ j=k) :
    EmptyAt p a b c ↔ area p a b c*test p a b c k≤0 := by
  refine ⟨fun h => h k,fun h j => ?_⟩
  have repeated := repeat_test (p a) (p b) (p c)
  rcases all j with rfl|rfl|rfl|rfl
  · simp [test,repeated.1]
  · simp [test,repeated.2.1]
  · simp [test,repeated.2.2]
  · exact h

theorem face_iff {p : Sites (Fin 4)} (a : NoCollinear p) (b : NoCocircular p) (i : Fin 4) :
    tri i ∈ LocalFaces.labelledTriangles p Finset.univ ↔ 0<weight p i := by
  have go (j k l m : Fin 4) (eqn : tri m={j,k,l}) (all : ∀ z,z=j ∨ z=k ∨ z=l ∨ z=m)
      (diff : j≠k ∧ j≠l ∧ k≠l)
      (prod : area p j k l*test p j k l m = -weight p m) :
      tri m ∈ LocalFaces.labelledTriangles p Finset.univ ↔ 0<weight p m := by
    rw [eqn, triangle_iff p (a _ _ _ diff.1 diff.2.1 diff.2.2),sole p j k l m all,prod]
    have nonzero := nz a b m
    exact ⟨fun h => lt_of_le_of_ne (by linarith) nonzero.symm,fun h => by linarith⟩
  fin_cases i
  · apply go 1 2 3 0 (by decide) (by decide) (by decide)
    simp [weight,cofactor,incircle,orient];ring
  · apply go 0 2 3 1 (by decide) (by decide) (by decide)
    simp [weight,cofactor,incircle,orient];ring
  · apply go 0 1 3 2 (by decide) (by decide) (by decide)
    simp [weight,cofactor,incircle,orient];ring
  · apply go 0 1 2 3 (by decide) (by decide) (by decide)
    simp [weight,cofactor,incircle,orient];ring

theorem chosen {p : Sites (Fin 4)} (a : NoCollinear p) (b : NoCocircular p) :
    classify p = some (encode (mask p)) := by
  classical
  simp only [geometric,a,b,and_self,ite_true]
  congr 1
  ext F
  constructor
  · intro hit
    have shape : F.card=3 := (Finset.mem_filter.mp hit).2.1
    have cover : ∀ U : Finset (Fin 4), U.card=3 → ∃ i,U=tri i := by decide +kernel
    obtain ⟨i,rfl⟩ := cover F shape
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(face_iff a b i).mp hit⟩,rfl⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (face_iff a b i).mpr (Finset.mem_filter.mp hi).2

private theorem squared_distance (p : Sites (Fin 4)) (z : Point) :
    ∑ i,weight p i*normSq (p i-z) = (test p 0 1 2 3)^2 := by
  simp only [weight,show ∀ i, cofactor p i*test p 0 1 2 3*normSq (p i-z) =
    (cofactor p i*normSq (p i-z))*test p 0 1 2 3 by intro i;ring,←Finset.sum_mul]
  rw [show ∑ i,cofactor p i*normSq (p i-z) = test p 0 1 2 3 by
    simp [Fin.sum_univ_succ,cofactor,incircle,orient,normSq];ring];ring

theorem size {p : Sites (Fin 4)} (b : NoCocircular p) :
    (mask p).card=2 ∨ (mask p).card=3 := by
  classical
  let S := mask p
  have small : ¬S.card≤1 := by
    intro h
    have one : ∃ i : Fin 4,∀ j∈S,j=i := by
      rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
      · exact ⟨0,by simp [e]⟩
      · exact ⟨i,fun j hj => Finset.card_le_one.mp h j hj i hi⟩
    obtain ⟨i,only⟩ := one
    have nonpos : ∑ j,weight p j*normSq (p j-p i)≤0 := by
      apply Finset.sum_nonpos
      intro j _
      by_cases hj : j∈S
      · rw [only j hj,sub_self];simp [normSq]
      · have w : weight p j ≤ 0 := by simpa [S,mask] using hj
        exact mul_nonpos_of_nonpos_of_nonneg w (by unfold normSq;positivity)
    rw [squared_distance] at nonpos
    exact (sq_pos_of_ne_zero (b 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).not_ge nonpos
  have big : S.card < 4 := by
    by_contra! h
    have le : S.card ≤ 4 := Finset.card_le_univ S
    have full : S = Finset.univ := Finset.eq_univ_of_card _ (by simpa using le_antisymm le h)
    have pos : 0 < ∑ i,weight p i := Finset.sum_pos (fun i _ => (Finset.mem_filter.mp
      (show i∈S from full ▸ Finset.mem_univ i)).2) Finset.univ_nonempty
    rw [weight_sum] at pos;exact pos.false
  change S.card=2 ∨ S.card=3
  omega

theorem supporting_iff {p : Sites (Fin 4)} (a : NoCollinear p) (b : NoCocircular p) :
    0 < area p 0 1 2 * area p 0 1 3 ↔ ((2 : Fin 4)∈mask p ↔ (3 : Fin 4)∉mask p) := by
  have Δ : 0 < (test p 0 1 2 3)^2 := sq_pos_of_ne_zero
    (b 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have mul : weight p 2*weight p 3=-(area p 0 1 2 * area p 0 1 3)*(test p 0 1 2 3)^2 := by
    simp [weight,cofactor];ring
  rw [show 0 < area p 0 1 2 * area p 0 1 3 ↔ weight p 2*weight p 3<0 by
    rw [mul,neg_mul,neg_lt_zero,mul_pos_iff_of_pos_right Δ]]
  simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and,not_lt]
  have x := nz a b 2
  have y := nz a b 3
  rw [mul_neg_iff]
  grind

end
end MostLikelyDelaunay.GaussianFourGeometry
