-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.FaceWitness

namespace MostLikelyDelaunay.BoxTransport

open CompletionBoxes GridCurves VoronoiSegment

def move (b : Box) (v : Point) (t : ℚ) : Box :=
  ⟨along b.centre v t,(1-t)*b.radius⟩

theorem keeps_face {V : Finset Point} {b : Box} {v : Point} {t : ℚ} (hv : v ∈ V)
    (positive : 0 < b.radius)
    (safe : ∀ x, b.contains x → realPoint x ∈ interior (FaceSites.face V))
    (low : 0 ≤ t) (high : t < 1) :
    0 < (move b v t).radius ∧
      ∀ x, (move b v t).contains x → realPoint x ∈ interior (FaceSites.face V) := by
  have st := sub_pos.mpr high
  refine ⟨mul_pos st positive,?_⟩
  intro x hx
  let p := along b.centre v t
  let h : Point := (b.centre.1+(x.1-p.1)/(1-t),b.centre.2+(x.2-p.2)/(1-t))
  have bound (x p a : ℚ) (small : |x-p| < (1-t)*b.radius) :
      |a+(x-p)/(1-t)-a| < b.radius := by
    rw [add_sub_cancel_left,abs_div,abs_of_pos st]
    exact (div_lt_iff₀ st).mpr (mul_comm (1-t) b.radius ▸ small)
  have inside : b.contains h := ⟨bound _ _ _ hx.1,bound _ _ _ hx.2⟩
  have same : along h v t = x := by
    apply Prod.ext <;> dsimp [along,h,p] <;> field_simp [st.ne'] <;> ring
  exact same ▸ FaceWitness.along_interior (safe h inside) hv low high

def trim (b : Box) (gs : List RationalClearance.Constraint) : Box :=
  ⟨b.centre,min b.radius (RationalClearance.makeBox b.centre gs).radius⟩

theorem trim_spec (b : Box) (gs : List RationalClearance.Constraint) (positive : 0 < b.radius)
    (strict : ∀ g ∈ gs, 0 < RationalClearance.value g b.centre) :
    0 < (trim b gs).radius ∧ ∀ x, (trim b gs).contains x →
      b.contains x ∧ ∀ g ∈ gs, 0 < RationalClearance.value g x := by
  obtain ⟨pos,holds⟩ := RationalClearance.preserves b.centre gs strict
  refine ⟨lt_min positive pos,?_⟩
  intro x hx
  exact ⟨⟨hx.1.trans_le (min_le_left ..),hx.2.trans_le (min_le_left ..)⟩,
    holds x ⟨hx.1.trans_le (min_le_right ..),hx.2.trans_le (min_le_right ..)⟩⟩

end MostLikelyDelaunay.BoxTransport
