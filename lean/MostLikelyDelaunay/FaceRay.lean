-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.VoronoiSegment
import MostLikelyDelaunay.RationalClearance

namespace MostLikelyDelaunay.FaceRay

open GridCurves VoronoiSegment

def guards (cs : List Point) : List RationalClearance.Constraint :=
  cs.map (fun c => .outsideDisk c 1)

def step (cs : List Point) (h v : Point) : ℚ :=
  let δ := (RationalClearance.makeBox v (guards cs)).radius
  min (1/2) (δ/(2*(|v.1-h.1|+|v.2-h.2|+1)))

def time (cs : List Point) (c h v : Point) : ℚ :=
  let t := first cs.toFinset c h v
  if t < 1 then t else 1-step cs h v

theorem time_spec (cs : List Point) (c h v : Point) (hc : c ∈ cs.toFinset)
    (sep : ∀ a ∈ cs.toFinset, ∀ b ∈ cs.toFinset, a ≠ b → 4 ≤ sq a b)
    (nearest : ∀ d ∈ cs.toFinset, 0 ≤ gap c d h) (outside : 1 < sq v c)
    (transverse : ∀ d ∈ cs.toFinset, d ≠ c → v ≠ mid c d → orient v (mid c d) h ≠ 0) :
    let t := time cs c h v
    0 ≤ t ∧ t < 1 ∧ ∀ d ∈ cs.toFinset, 1 < sq (along h v t) d := by
  obtain ⟨lo,hi,free⟩ := uncovered cs.toFinset c h v hc sep nearest outside transverse
  dsimp only [time]
  split_ifs with early
  · exact ⟨lo,early,free⟩
  have last := le_antisymm hi (le_of_not_gt early)
  rw [last] at free
  have safe (c) (hc : c ∈ cs) : 1 < sq v c := by
    simpa [along] using free c (List.mem_toFinset.mpr hc)
  let gs := guards cs
  let δ := (RationalClearance.makeBox v gs).radius
  have cert := RationalClearance.preserves v gs (by
    intro g hg
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hg
    change 0 < sq v d - 1
    exact sub_pos.mpr (safe d hd))
  have pos : 0 < δ := cert.1
  let D := |v.1-h.1|+|v.2-h.2|+1
  have dpos : 0 < D := by dsimp [D]; positivity
  let s := step cs h v
  have spos : 0 < s := lt_min (by norm_num) (div_pos pos (mul_pos (by norm_num) dpos))
  have small : s ≤ 1/2 := min_le_left ..
  have smallD : s ≤ δ / (2*D) := min_le_right ..
  have sD : s*D < δ := by linarith only [(le_div_iff₀ (by positivity : 0<2*D)).1 smallD,pos]
  refine ⟨by change 0 ≤ 1-s; linarith only [small],by change 1-s < 1; linarith only [spos],?_⟩
  have coord (a b : ℚ) (hD : |b-a| ≤ D) : |a + (1-s)*(b-a)-b| < δ := by
    rw [show a+(1-s)*(b-a)-b= -(s*(b-a)) by ring,abs_neg,abs_mul,abs_of_pos spos]
    exact (mul_le_mul_of_nonneg_left hD spos.le).trans_lt sD
  have inBox : (RationalClearance.makeBox v gs).contains (along h v (1-s)) := by
    constructor
    · exact coord _ _ (by dsimp [D]; linarith only [abs_nonneg (v.2-h.2)])
    · exact coord _ _ (by dsimp [D]; linarith only [abs_nonneg (v.1-h.1)])
  intro d hd
  have positive := cert.2 _ inBox (.outsideDisk d 1)
    (List.mem_map.mpr ⟨d,List.mem_toFinset.mp hd,rfl⟩)
  exact sub_pos.mp positive

end MostLikelyDelaunay.FaceRay
