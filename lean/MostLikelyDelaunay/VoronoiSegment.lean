-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.GenericPlacement

namespace MostLikelyDelaunay.VoronoiSegment

open GridCurves

def sq (x c : Point) : ℚ := (x.1-c.1)^2+(x.2-c.2)^2

def mid (a b : Point) : Point := ((a.1+b.1)/2,(a.2+b.2)/2)

def along (h v : Point) (t : ℚ) : Point := (h.1+t*(v.1-h.1),h.2+t*(v.2-h.2))

def gap (c d x : Point) : ℚ := sq x d - sq x c

def crossing (c d h v : Point) := gap c d h / (gap c d h - gap c d v)

theorem affine (c d h v : Point) (t : ℚ) :
    gap c d (along h v t) = (1-t)*gap c d h + t*gap c d v := by
  unfold gap sq along
  ring

theorem unique_contact (x c d : Point) (sep : 4 ≤ sq c d)
    (hc : sq x c ≤ 1) (hd : sq x d ≤ 1) : x = mid c d := by
  have iden : (2*x.1-c.1-d.1)^2+(2*x.2-c.2-d.2)^2 = 2*sq x c + 2*sq x d - sq c d := by
    unfold sq; ring
  have zero₁ : (2*x.1-c.1-d.1)^2 = 0 := by
    linarith only [iden,hc,hd,sep,sq_nonneg (2*x.2-c.2-d.2),sq_nonneg (2*x.1-c.1-d.1)]
  have zero₂ : (2*x.2-c.2-d.2)^2 = 0 := by
    linarith only [iden,hc,hd,sep,zero₁,sq_nonneg (2*x.2-c.2-d.2)]
  apply Prod.ext <;> dsimp [mid]
  · linarith only [sq_eq_zero_iff.mp zero₁]
  · linarith only [sq_eq_zero_iff.mp zero₂]

def times (C : Finset Point) (c h v : Point) : Finset ℚ :=
  insert 1 ((C.filter (fun d => gap c d v < 0)).image (fun d => crossing c d h v))

def first (C : Finset Point) (c h v : Point) : ℚ :=
  (times C c h v).min' ⟨1,Finset.mem_insert_self ..⟩

private theorem ratio {u v : ℚ} (hu : 0 ≤ u) (hv : v < 0) :
    0 ≤ u/(u-v) ∧ u/(u-v) < 1 := by
  have h : 0<u-v := by linarith
  exact ⟨div_nonneg hu h.le,(div_lt_one h).2 (by linarith)⟩

theorem exit_spec (C : Finset Point) (c h v : Point)
    (nearest : ∀ d ∈ C, 0 ≤ gap c d h) :
    let t := first C c h v
    0 ≤ t ∧ t ≤ 1 ∧ (∀ d ∈ C, 0 ≤ gap c d (along h v t)) ∧
      (t = 1 ∨ ∃ d ∈ C, d ≠ c ∧ gap c d (along h v t) = 0) := by
  intro t
  have member : t ∈ times C c h v := Finset.min'_mem ..
  have least : ∀ u ∈ times C c h v, t ≤ u := fun u hu => Finset.min'_le _ u hu
  have cap := least 1 (Finset.mem_insert_self ..)
  have nonneg : 0 ≤ t := by
    rcases Finset.mem_insert.mp member with eq | l
    · rw [eq]; norm_num
    · obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp l
      obtain ⟨mem,neg⟩ := Finset.mem_filter.mp hd
      exact eq ▸ (ratio (nearest d mem) neg).1
  refine ⟨nonneg,cap,?_,?_⟩
  · intro d hd
    rw [affine]
    by_cases neg : gap c d v < 0
    · have den : 0<gap c d h-gap c d v := by linarith only [nearest d hd,neg]
      have ct := least _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hd,neg⟩)))
      have prod := (le_div_iff₀ den).1 ct
      linarith only [prod]
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr cap) (nearest d hd))
        (mul_nonneg nonneg (le_of_not_gt neg))
  · rcases Finset.mem_insert.mp member with eq | l
    · exact Or.inl eq
    · obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp l
      obtain ⟨mem,neg⟩ := Finset.mem_filter.mp hd
      have dn : d ≠ c := by rintro rfl; simp [gap] at neg
      have den : 0<gap c d h-gap c d v := by linarith only [nearest d mem,neg]
      refine Or.inr ⟨d,mem,dn,?_⟩
      rw [affine,← eq]
      unfold crossing
      field_simp
      ring

theorem uncovered (C : Finset Point) (c h v : Point) (hc : c ∈ C)
    (sep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 4 ≤ sq a b)
    (nearest : ∀ d ∈ C, 0 ≤ gap c d h) (outside : 1 < sq v c)
    (transverse : ∀ d ∈ C, d ≠ c → v ≠ mid c d → orient v (mid c d) h ≠ 0) :
    let t := first C c h v
    0 ≤ t ∧ t ≤ 1 ∧ ∀ d ∈ C, 1 < sq (along h v t) d := by
  intro t
  obtain ⟨low,high,near,finish⟩ := exit_spec C c h v nearest
  refine ⟨low,high,?_⟩
  have free : 1 < sq (along h v t) c := by
    rcases finish with last | ⟨d,hd,ne,tie⟩
    · change first C c h v = 1 at last
      simpa [t,last,along] using outside
    · by_contra! bad
      change gap c d (along h v t) = 0 at tie
      have hit := unique_contact (along h v t) c d (sep c hc d hd ne.symm) bad
        (by unfold gap at tie; linarith)
      have off : v ≠ mid c d := by
        intro eq
        have e := eq.trans hit.symm
        have := congrArg (fun p => sq p c) e
        linarith only [outside,this,bad]
      apply transverse d hd ne off
      rw [← hit]
      unfold orient along
      ring
  intro d hd
  exact free.trans_le (sub_nonneg.mp (near d hd))

end MostLikelyDelaunay.VoronoiSegment
