-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GeometryArea

namespace MostLikelyDelaunay.GeometryRead

open IncirclePolynomial LocalCircumdisk LocalFaces CellRealization GeometryLabels GeometryArea

private theorem sub_sq (x z o : Point) : sqdist (x-o) (z-o)=sqdist x z := by
  rw [sqdist,sqdist,show (x-o)-(z-o)=x-z by abel]

theorem shift {I : Type*} [DecidableEq I] (P : I→Point) (T : Finset I) (o : Point) :
    labelledTriangles (fun i => P i-o) T = labelledTriangles P T := by
  classical
  ext F
  simp only [labelledTriangles,Finset.mem_filter,Finset.mem_powerset]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · rintro ⟨z,R,eq,le⟩
    have scale (i) : sqdist (P i-o) z=sqdist (P i) (z+o) := by
      simpa only [add_sub_cancel_right] using sub_sq (P i) (z+o) o
    exact ⟨z+o,R,fun i hi => (scale i).symm.trans (eq i hi),fun i hi => (le i hi).trans_eq (scale i)⟩
  · rintro ⟨z,R,eq,le⟩
    exact ⟨z-o,R,fun i hi => (sub_sq ..).trans (eq i hi),fun i hi => (le i hi).trans_eq (sub_sq ..).symm⟩

private theorem localSq (c : Cell) (p : GridCurves.Point) :
    sqdist (GridCurves.realPoint p-LatticePacking.centre c.pos) 0 = (VoronoiSegment.sq p (centre c.pos):ℝ) := by
  simp [sqdist,normSq,GridCurves.realPoint,LatticePacking.centre,VoronoiSegment.sq,centre]

private theorem base_sq (c : Cell) (i : Fin 4) : sqdist (centered c i) 0=1 := by
  rw [sqdist,sub_zero,←sq_radius,local_unit]; norm_num

theorem triple {c : Cell} (par : 0<c.t ∧ c.t<1/4) (P : Fin 4→Point) {h : ℝ}
    (bound : h≤1/800) (fine : h≤(c.t:ℝ)/800) (small : ∀ i,radius (P i-centered c i)≤h)
    (i : Fin 4) :
    0 < -hand c * area P i ∧
    circumdisk (P (tri i).1) (P (tri i).2.1) (P (tri i).2.2) ⊆ {x | normSq x < (11/10:ℝ)^2} := by
  let p := centered c
  let d (j : Fin 4) := P j-p j
  let a := (tri i).1
  let b := (tri i).2.1
  let k := (tri i).2.2
  have ht : 0<(c.t:ℝ) := by exact_mod_cast par.1
  have weak := base_area c par i
  change _≤ -hand c*orient (p a) (p b) (p k) at weak
  have mag : (c.t:ℝ)≤ |orient (p a) (p b) (p k)| := by
    rcases hand_cases c with e|e <;> rw [e] at weak <;> simpa only [neg_one_mul,neg_neg,one_mul] using
      (weak.trans (by first | simpa [e] using neg_le_abs (orient (p a) (p b) (p k)) | simpa [e] using le_abs_self (orient (p a) (p b) (p k))))
  have same (j) : p j+d j=P j := by dsimp [d]; abel
  have ⟨low,sgn⟩ := orientation_stability _ _ _ _ _ _ bound ht fine (local_unit c a) (local_unit c b)
    (local_unit c k) mag (small a) (small b) (small k)
  have confined := circumdisk_contained _ _ _ _ _ _ bound ht fine (local_unit c a) (local_unit c b)
    (local_unit c k) mag (small a) (small b) (small k)
  change _≤|orient (p a+d a) (p b+d b) (p k+d k)| at low
  change (0<orient (p a+d a) (p b+d b) (p k+d k) ↔ _) at sgn
  change circumdisk (p a+d a) (p b+d b) (p k+d k) ⊆ _ at confined
  rw [same,same,same] at low sgn confined
  refine ⟨?_,confined⟩
  change 0< -hand c*orient (P a) (P b) (P k)
  have nz := abs_pos.mp ((half_pos ht).trans_le low)
  rcases hand_cases c with e|e
  · rw [e,neg_one_mul] at weak ⊢
    have hh : ¬0<orient (p a) (p b) (p k) := by linarith
    have hle := le_of_not_gt (fun hn => hh (sgn.mp hn))
    exact neg_pos.mpr (lt_of_le_of_ne hle nz)
  · rw [e,neg_neg,one_mul] at weak ⊢
    exact sgn.mpr (ht.trans_le weak)

end MostLikelyDelaunay.GeometryRead
