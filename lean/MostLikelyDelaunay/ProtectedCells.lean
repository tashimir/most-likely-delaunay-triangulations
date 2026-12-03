-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.RationalGridInsertion
import MostLikelyDelaunay.LocalCircumdisk

namespace MostLikelyDelaunay.ProtectedCells

open GridCurves RationalGridInsertion

abbrev Center := ℝ × ℝ

noncomputable def distanceSq (x : Point) (o : Center) := LocalCircumdisk.sqdist (realPoint x) o

private theorem affine_parameter {a b c : Point} (ne : a ≠ b) (col : orient a b c = 0) :
    ∃ t : ℚ, c.1 = a.1+t*(b.1-a.1) ∧ c.2 = a.2+t*(b.2-a.2) := by
  unfold orient at col
  by_cases hx : b.1-a.1 = 0
  · have hy : b.2-a.2 ≠ 0 := by
      intro z
      exact ne (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp z).symm)
    rw [hx,zero_mul,zero_sub,neg_eq_zero] at col
    have same := (mul_eq_zero.mp col).resolve_left hy
    refine ⟨(c.2-a.2)/(b.2-a.2),?_,?_⟩
    · rw [hx,mul_zero,add_zero,sub_eq_zero.mp same]
    · field_simp
      ring
  · refine ⟨(c.1-a.1)/(b.1-a.1),?_,?_⟩
    · field_simp
      ring
    · field_simp
      linarith only [col]

theorem distinct_on_circle {a b c : Point} {o : Center} {r : ℝ}
    (ha : distanceSq a o = r) (hb : distanceSq b o = r) (hc : distanceSq c o = r)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : orient a b c ≠ 0 := by
  intro col
  obtain ⟨t,hx,hy⟩ := affine_parameter ab col
  have notZero : t ≠ 0 := by
    intro eq
    exact ac (Prod.ext (by simpa [eq] using hx.symm) (by simpa [eq] using hy.symm))
  have notOne : t ≠ 1 := by
    intro eq
    apply bc
    apply Prod.ext <;> simp_all
  have t₀ : (t:ℝ) ≠ 0 := by exact_mod_cast notZero
  have t₁ : (t:ℝ) ≠ 1 := by exact_mod_cast notOne
  have x : (c.1:ℝ) = a.1+(t:ℝ)*((b.1:ℝ)-a.1) := by exact_mod_cast hx
  have y : (c.2:ℝ) = a.2+(t:ℝ)*((b.2:ℝ)-a.2) := by exact_mod_cast hy
  let D := ((b.1:ℝ)-a.1)^2+((b.2:ℝ)-a.2)^2
  have hD : D ≠ 0 := by
    intro hz
    apply ab
    have z₁ : (a.1:ℝ) = b.1 := by
      apply eq_of_sub_eq_zero
      nlinarith only [hz,sq_nonneg ((b.2:ℝ)-a.2),sq_nonneg ((a.1:ℝ)-b.1)]
    have z₂ : (a.2:ℝ) = b.2 := by
      apply eq_of_sub_eq_zero
      nlinarith only [hz,sq_nonneg ((b.1:ℝ)-a.1),sq_nonneg ((a.2:ℝ)-b.2)]
    exact Prod.ext (by exact_mod_cast z₁) (by exact_mod_cast z₂)
  have eq : (t:ℝ)*((t:ℝ)-1)*D = 0 := by
    calc
      _ = (distanceSq c o-r) - (t:ℝ)*(distanceSq b o-r) +
          ((t:ℝ)-1)*(distanceSq a o-r) := by
        simp only [distanceSq,LocalCircumdisk.sqdist,IncirclePolynomial.normSq,
          realPoint,Prod.fst_sub,Prod.snd_sub,D,x,y]
        ring
      _ = 0 := by rw [ha,hb,hc]; ring
  exact (mul_ne_zero (mul_ne_zero t₀ (sub_ne_zero.mpr t₁)) hD) eq

private theorem zero_of_circle {a b c x : Point} {o : Center} {r : ℝ}
    (ha : distanceSq a o = r) (hb : distanceSq b o = r) (hc : distanceSq c o = r)
    (hx : distanceSq x o = r) : incircle a b c x = 0 := by
  have eq := LocalCircumdisk.circle_power (realPoint a) (realPoint b) (realPoint c) (realPoint x) o ha hb hc
  rw [incircle_real,show LocalCircumdisk.sqdist (realPoint x) o = r from hx,sub_self,mul_zero] at eq
  exact_mod_cast eq

theorem at_most_two {S : Finset Point} {x : Point} (fresh : Fresh S x) (o : Center) (r : ℝ)
    (hits : distanceSq x o = r) : (S.filter (fun y => distanceSq y o = r)).card ≤ 2 := by
  classical
  by_contra! more
  obtain ⟨A,sub,sz⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from more)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp sz
  have ha := Finset.mem_filter.mp (sub (show a ∈ ({a,b,c}:Finset Point) by simp))
  have hb := Finset.mem_filter.mp (sub (show b ∈ ({a,b,c}:Finset Point) by simp))
  have hc := Finset.mem_filter.mp (sub (show c ∈ ({a,b,c}:Finset Point) by simp))
  exact fresh.2.2 a ha.1 b hb.1 c hc.1 (distinct_on_circle ha.2 hb.2 hc.2 ab ac bc)
    (zero_of_circle ha.2 hb.2 hc.2 hits)

inductive Insertions {α : Type*} (region : α → Point → Prop) : Finset Point → Finset Point → Prop where
  | done (S) : Insertions region S S
  | add {S T x} (fresh : Fresh S x) (away : ∀ i, ¬region i x)
      (next : Insertions region (insert x S) T) : Insertions region S T

theorem preserves {α : Type*} (region : α → Point → Prop) [∀ i,DecidablePred (region i)]
    {S T : Finset Point} (steps : Insertions region S T) :
    (∀ i, T.filter (region i) = S.filter (region i)) ∧
    (∀ o r, 4 ≤ (T.filter (fun y => distanceSq y o = r)).card →
      T.filter (fun y => distanceSq y o = r) = S.filter (fun y => distanceSq y o = r)) := by
  induction steps with
  | done S => exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  | @add S T x fresh away next ih =>
    refine ⟨fun i => (ih.1 i).trans (by simp [Finset.filter_insert,away i]),?_⟩
    intro o r four
    have eq := ih.2 o r four
    rw [eq] at four ⊢
    by_cases hit : distanceSq x o = r
    · have small := at_most_two fresh o r hit
      rw [Finset.filter_insert] at four
      simp [hit] at four
      have size := Finset.card_insert_le x (S.filter (fun y => distanceSq y o = r))
      exact (Nat.not_succ_le_self 3 (four.trans (size.trans (Nat.add_le_add_right small 1)))).elim
    · simp [Finset.filter_insert,hit]

def EmptyDisk (S : Finset Point) (o : Center) (r : ℝ) : Prop :=
  ∀ p ∈ S, r ≤ distanceSq p o

theorem includes_initial {α : Type*} {region : α → Point → Prop} {S T : Finset Point}
    (steps : Insertions region S T) : S ⊆ T := by
  induction steps with
  | done _ => exact fun _ h => h
  | add _ _ _ ih => exact fun _ h => ih (Finset.mem_insert_of_mem h)

theorem only_protected {α : Type*} (region : α → Point → Prop)
    (kept : Center → ℝ → Prop) {S T : Finset Point} (steps : Insertions region S T)
    (witness : ∀ o r, EmptyDisk S o r → 4 ≤ (S.filter (fun p => distanceSq p o = r)).card →
      ¬kept o r → ∃ p ∈ T, distanceSq p o < r)
    (o : Center) (r : ℝ) (empty : EmptyDisk T o r)
    (four : 4 ≤ (T.filter (fun p => distanceSq p o = r)).card) : kept o r := by
  classical
  have old : EmptyDisk S o r := fun p hp => empty p (includes_initial steps hp)
  have eq := (preserves region steps).2 o r four
  by_contra h
  obtain ⟨p,hp,hit⟩ := witness o r old (eq ▸ four) h
  exact (empty p hp).not_gt hit

end MostLikelyDelaunay.ProtectedCells
