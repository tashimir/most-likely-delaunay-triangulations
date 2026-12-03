-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.FaceCatalogue
import MostLikelyDelaunay.VoronoiSegment

namespace MostLikelyDelaunay.ChargeSlice

open GridCurves FaceCatalogue VoronoiSegment

def proj (k : ℚ) (p : Point) : ℚ := p.1+k*p.2

private def slopes (S : Finset Point) : Finset ℚ :=
  insert 0 ((S ×ˢ S).image (fun ab => (ab.2.1-ab.1.1)/(ab.1.2-ab.2.2)))

def chooseSlope (S : Finset Point) : ℚ := (slopes S).max' ⟨0,Finset.mem_insert_self ..⟩ + 1

theorem injective_on (S : Finset Point) : Set.InjOn (proj (chooseSlope S)) (S : Set Point) := by
  intro a ha b hb eq
  have iden : chooseSlope S*(a.2-b.2) = b.1-a.1 := by unfold proj at eq; linarith
  by_cases same : a.2=b.2
  · rw [same,sub_self,mul_zero] at iden
    exact Prod.ext (by linarith only [iden]) same
  · have member : (b.1-a.1)/(a.2-b.2) ∈ slopes S := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩)
    have cap := Finset.le_max' (slopes S) _ member
    have top := (eq_div_iff (sub_ne_zero.mpr same)).mpr iden
    have bad := top.le.trans cap
    unfold chooseSlope at bad
    linarith

def middle (k : ℚ) (V : Finset Point) : Finset Point :=
  V.filter fun p => (∃ a ∈ V, proj k a < proj k p) ∧ ∃ b ∈ V, proj k p < proj k b

theorem middle_mono {V S : Finset Point} (k : ℚ) (sub : V ⊆ S) : middle k V ⊆ middle k S := by
  intro p hp
  obtain ⟨hv,⟨a,ha,lo⟩,b,hb,hi⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨sub hv,⟨a,sub ha,lo⟩,b,sub hb,hi⟩

theorem count_middle {V : Finset Point} {k : ℚ} (two : 2 ≤ V.card)
    (inj : Set.InjOn (proj k) (V : Set Point)) : (middle k V).card + 2 = V.card := by
  have nonempty : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha,lo⟩ := Finset.exists_min_image V (proj k) nonempty
  obtain ⟨b,hb,hi⟩ := Finset.exists_max_image V (proj k) nonempty
  have ab : a ≠ b := by
    rintro rfl
    have single : V ⊆ {a} := by
      intro p hp
      exact Finset.mem_singleton.mpr (inj hp ha (le_antisymm (hi p hp) (lo p hp)))
    have small := Finset.card_le_card single
    simp only [Finset.card_singleton] at small
    omega
  have eq : middle k V = (V.erase a).erase b := by
    ext p
    constructor
    · intro hp
      obtain ⟨hv,⟨l,hl,left⟩,r,hr,right⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨fun e => (not_lt_of_ge (hi r hr)) (e ▸ right),
        Finset.mem_erase.mpr ⟨fun e => (not_lt_of_ge (lo l hl)) (e ▸ left),hv⟩⟩
    · intro hp
      obtain ⟨pb,rest⟩ := Finset.mem_erase.mp hp
      obtain ⟨pa,hv⟩ := Finset.mem_erase.mp rest
      exact Finset.mem_filter.mpr ⟨hv,⟨a,ha,lt_of_le_of_ne (lo p hv) (fun e => pa (inj ha hv e).symm)⟩,
        b,hb,lt_of_le_of_ne (hi p hv) (fun e => pb (inj hv hb e))⟩
  rw [eq]
  have aCount := Finset.card_erase_add_one ha
  have bCount := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ab.symm,hb⟩ : b ∈ V.erase a)
  omega

def sliceTime (k : ℚ) (a p b : Point) : ℚ := (proj k p - proj k a)/(proj k b - proj k a)

theorem chord {a p b : Point} {k : ℚ} (lo : proj k a < proj k p) (hi : proj k p < proj k b) :
    let t := sliceTime k a p b
    0 < t ∧ t < 1 ∧ proj k (along a b t) = proj k p := by
  let t := sliceTime k a p b
  have den := sub_pos.mpr (lo.trans hi)
  have positive : 0 < t := div_pos (sub_pos.mpr lo) den
  have small : t < 1 := (div_lt_one den).mpr (sub_lt_sub_right hi _)
  have cross : t*(proj k b-proj k a) = proj k p - proj k a := div_mul_cancel₀ _ den.ne'
  have aff : proj k (along a b t) = proj k a + t*(proj k b-proj k a) := by
    unfold proj along
    ring
  exact ⟨positive,small,by rw [aff,cross]; ring⟩

theorem slice_ne {S : Finset Point} {d : Circle} {a p b : Point} {k : ℚ}
    (ha : a ∈ onCircle S d) (hp : p ∈ onCircle S d) (hb : b ∈ onCircle S d)
    (lo : proj k a < proj k p) (hi : proj k p < proj k b) :
    (along a b (sliceTime k a p b)).2 ≠ p.2 := by
  let t := sliceTime k a p b
  let q := along a b t
  have projected : proj k q = proj k p := (chord lo hi).2.2
  have radial (x : Point) (hx : x ∈ onCircle S d) : ProtectedCells.distanceSq x (realPoint d.1) = (d.2 : ℝ) := by
    rw [real_distance,(Finset.mem_filter.mp hx).2]
  have noncol := ProtectedCells.distinct_on_circle (radial a ha) (radial b hb) (radial p hp)
    (fun e => (lo.trans hi).ne (congrArg (proj k) e)) (fun e => lo.ne (congrArg (proj k) e))
    (fun e => hi.ne (congrArg (proj k) e.symm))
  intro equalY
  change q.2 = p.2 at equalY
  have eq : q = p := Prod.ext (by unfold proj at projected; rw [equalY] at projected; exact add_right_cancel projected) equalY
  apply noncol
  rw [← eq]
  unfold q along orient
  ring

end MostLikelyDelaunay.ChargeSlice
