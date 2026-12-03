-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.FaceCatalogue
import MostLikelyDelaunay.VoronoiSegment

namespace MostLikelyDelaunay.ChargeSeparation

open GridCurves FaceCatalogue VoronoiSegment

def ray (p w : Point) (s : ℚ) : Point := (p.1+s*w.1,p.2+s*w.2)

def power (d : Circle) (p : Point) : ℚ := sq p d.1 - d.2
def difference (d e : Circle) (p : Point) : ℚ := power e p - power d p

def Hits (S : Finset Point) (d : Circle) (p w : Point) : Prop :=
  p ∈ onCircle S d ∧ ∃ a∈onCircle S d, ∃ b∈onCircle S d,
    p ≠ a ∧ p ≠ b ∧ a ≠ b ∧ ∃ t s : ℚ,
    0 < t ∧ t < 1 ∧ 0 < s ∧ along a b t = ray p w s

theorem affine (d e : Circle) (a b : Point) (t : ℚ) :
    difference d e (along a b t) = (1-t)*difference d e a + t*difference d e b := by
  unfold difference power VoronoiSegment.sq along; dsimp; ring

private theorem affine_ray (d e : Circle) (p w : Point) (s : ℚ) :
    difference d e (ray p w s) = (1-s)*difference d e p + s*difference d e (ray p w 1) := by
  unfold ray difference power VoronoiSegment.sq; dsimp; ring

private theorem zero_at {S : Finset Point} {d : Circle} {p : Point} (h : p ∈ onCircle S d) :
    power d p = 0 := sub_eq_zero.mpr (Finset.mem_filter.mp h).2

private theorem real_at {d : Circle} {p : Point} (h : power d p = 0) :
    ProtectedCells.distanceSq p (toReal d).1 = (toReal d).2 := by
  have eq : RationalClearance.distSq d.1 p = d.2 := sub_eq_zero.mp h
  change ProtectedCells.distanceSq p (realPoint d.1) = (d.2:ℝ)
  rw [real_distance,eq]

private theorem common_three {d e : Circle} {p a b : Point}
    (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b)
    (pd : power d p = 0) (ad : power d a = 0) (bd : power d b = 0)
    (pe : power e p = 0) (ae : power e a = 0) (be : power e b = 0) : d = e := by
  obtain ⟨centres,radii⟩ := FaceSites.same_circle pa pb ab (real_at pd) (real_at ad) (real_at bd)
    (real_at pe) (real_at ae) (real_at be)
  exact toReal_injective (Prod.ext centres radii)

theorem chord_positive {S C : Finset Point} {d e : Circle} {p a b : Point} {t : ℚ}
    (ne : d ≠ e) (he : qualifies S C e)
    (pd : p ∈ onCircle S d) (pe : p ∈ onCircle S e)
    (ad : a ∈ onCircle S d) (bd : b ∈ onCircle S d)
    (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b) (lo : 0 < t) (hi : t < 1) :
    0 < difference d e (along a b t) := by
  have nonneg (q : Point) (hq : q ∈ onCircle S d) : 0 ≤ power e q :=
    sub_nonneg.mpr (he.1 q (Finset.mem_filter.mp hq).1)
  have strict : 0 < power e a ∨ 0 < power e b := by
    by_contra! none
    exact ne (common_three pa pb ab (zero_at pd) (zero_at ad) (zero_at bd) (zero_at pe)
      (le_antisymm none.1 (nonneg a ad)) (le_antisymm none.2 (nonneg b bd)))
  rw [affine,difference,difference,zero_at ad,zero_at bd,sub_zero,sub_zero]
  rcases strict with ha | hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hi) ha) (mul_nonneg lo.le (nonneg b bd))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hi).le (nonneg a ad)) (mul_pos lo hb)

private theorem ray_positive {S C : Finset Point} {d e : Circle} {p w : Point}
    (ne : d ≠ e) (he : qualifies S C e) (pe : p ∈ onCircle S e) (hits : Hits S d p w) :
    0 < difference d e (ray p w 1) := by
  obtain ⟨pd,a,ad,b,bd,pa,pb,ab,t,s,lo,hi,forward,eq⟩ := hits
  have pos := chord_positive ne he pd pe ad bd pa pb ab lo hi
  have base : difference d e p = 0 := by rw [difference,zero_at pe,zero_at pd,sub_zero]
  rw [eq,affine_ray,base,mul_zero,zero_add] at pos
  exact pos_of_mul_pos_right pos forward.le

theorem unique {S C : Finset Point} {d e : Circle} {p w : Point}
    (hd : qualifies S C d) (he : qualifies S C e)
    (dHits : Hits S d p w) (eHits : Hits S e p w) : d = e := by
  by_contra ne
  have pos := ray_positive ne he eHits.1 dHits
  have neg := ray_positive (Ne.symm ne) hd dHits.1 eHits
  unfold difference at pos neg
  linarith only [pos,neg]

end MostLikelyDelaunay.ChargeSeparation
