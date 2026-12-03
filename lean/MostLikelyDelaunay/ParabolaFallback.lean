-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GenericPosition

namespace MostLikelyDelaunay.ParabolaFallback

open GridCurves

def point (s t : ℚ) : Point := (s*t,s*t^2)

theorem orient_factor (s a b c : ℚ) :
    orient (point s a) (point s b) (point s c) =
      s^2*(b-a)*(c-a)*(c-b) := by unfold orient point; ring

theorem incircle_factor (s a b c d : ℚ) :
    incircle (point s a) (point s b) (point s c) (point s d) =
      -(s^4)*(b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c)*(a+b+c+d) := by
  unfold incircle normSq orient point; ring

def abscissa (i : Fin n) : ℚ := (i.val:ℚ)+1
def sites (s : ℚ) (n : ℕ) : Finset Point := Finset.univ.image (fun i : Fin n => point s (abscissa i))

theorem labels {s : ℚ} (hs : 0<s) (n : ℕ) : Function.Injective (fun i : Fin n => point s (abscissa i)) := by
  intro i j eq
  have x := congrArg Prod.fst eq
  change s*((i.val:ℚ)+1)=s*((j.val:ℚ)+1) at x
  have equal : (i.val:ℚ)=j.val := add_right_cancel (mul_left_cancel₀ hs.ne' x)
  exact Fin.ext (by exact_mod_cast equal)

theorem card {s : ℚ} (hs : 0<s) (n : ℕ) : (sites s n).card=n := by
  rw [sites,Finset.card_image_of_injective _ (labels hs n)]; simp

theorem general {s : ℚ} (hs : 0<s) (n : ℕ) : GenericPosition.general (sites s n) := by
  have diff {a b : Fin n} (h : point s (abscissa a) ≠ point s (abscissa b)) : abscissa b-abscissa a ≠ 0 :=
    sub_ne_zero.mpr (fun eq => h (congrArg (point s) eq.symm))
  constructor
  · intro a ha b hb c hc ab ac bc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
    rw [orient_factor]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs.ne') (diff ab)) (diff ac)) (diff bc)
  · intro a ha b hb c hc d hd ab ac ad bc bd cd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hd
    have pos : 0<abscissa i+abscissa j+abscissa k+abscissa l := by unfold abscissa; positivity
    rw [incircle_factor]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (pow_ne_zero _ hs.ne')) (diff ab)) (diff ac)) (diff ad)) (diff bc)) (diff bd)) (diff cd)) pos.ne'

theorem fallback (n : ℕ) : (sites 1 n).card=n ∧ GenericPosition.general (sites 1 n) :=
  ⟨card (by norm_num) _,general (by norm_num) _⟩

end MostLikelyDelaunay.ParabolaFallback
