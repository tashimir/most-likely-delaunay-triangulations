-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.ChargeSlice
import MostLikelyDelaunay.ChargeSeparation

namespace MostLikelyDelaunay.ChargeDirections

open GridCurves FaceCatalogue ChargeSlice ChargeSeparation VoronoiSegment

theorem hits_either {S : Finset Point} {d : Circle} {p : Point} {k : ℚ}
    (hp : p ∈ middle k (onCircle S d)) : Hits S d p (-k,1) ∨ Hits S d p (k,-1) := by
  obtain ⟨pv,⟨a,ha,lo⟩,b,hb,hi⟩ := Finset.mem_filter.mp hp
  let t := sliceTime k a p b
  let q := along a b t
  have cut := chord lo hi
  have projection : q.1+k*q.2 = p.1+k*p.2 := cut.2.2
  have pa : p ≠ a := fun eq => lo.ne (congrArg (proj k) eq.symm)
  have pb : p ≠ b := fun eq => hi.ne (congrArg (proj k) eq)
  have ab : a ≠ b := fun eq => (lo.trans hi).ne (congrArg (proj k) eq)
  have ne : q.2 ≠ p.2 := slice_ne ha pv hb lo hi
  rcases lt_or_gt_of_ne ne with neg | pos
  · right
    refine ⟨pv,a,ha,b,hb,pa,pb,ab,t,p.2-q.2,cut.1,cut.2.1,sub_pos.mpr neg,?_⟩
    change q = (p.1+(p.2-q.2)*k,p.2+(p.2-q.2)*(-1))
    exact Prod.ext (by linarith only [projection]) (by ring)
  · left
    refine ⟨pv,a,ha,b,hb,pa,pb,ab,t,q.2-p.2,cut.1,cut.2.1,sub_pos.mpr pos,?_⟩
    change q = (p.1+(q.2-p.2)*(-k),p.2+(q.2-p.2)*1)
    exact Prod.ext (by linarith only [projection]) (by ring)

end MostLikelyDelaunay.ChargeDirections
