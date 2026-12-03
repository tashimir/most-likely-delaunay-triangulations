-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullEvents
import Mathlib.Analysis.Convex.Join

namespace MostLikelyDelaunay.HullProbeLabels
open Set IncirclePolynomial

private theorem interpolate {P Q : Point} {S : Set Point} (inh:S.Nonempty)
    (h:P∈convexHull ℝ (insert Q S)) :
    ∃ t:ℝ, 0≤t ∧ t≤1 ∧ ∃ w∈convexHull ℝ S,P=(1-t) • Q+t • w := by
  rw [convexHull_insert inh,mem_convexJoin] at h
  obtain ⟨q,hq,w,hw,h⟩:=h
  have eq:q=Q:=hq
  rw [segment_eq_image,Set.mem_image] at h
  obtain ⟨t,ht,eq'⟩:=h
  exact ⟨t,ht.1,ht.2,w,hw,by simpa [eq] using eq'.symm⟩

theorem unchanged {P Q : Point} {S : Set Point} (inh:S.Nonempty) (distinct:Q≠P)
    (probe:Q∈convexHull ℝ (insert P S)) :
    P∉convexHull ℝ (insert Q S) ↔ P∉convexHull ℝ S := by
  refine ⟨fun out inside=>out (convexHull_mono (subset_insert _ _) inside),?_⟩
  intro out swallowed
  obtain ⟨t,ht,ut,x,hx,ex⟩:=interpolate inh probe
  obtain ⟨s,hs,us,y,hy,ey⟩:=interpolate inh swallowed
  have positive : 0<t := by
    by_contra! zero
    have t0:t=0 := le_antisymm zero ht
    simp [t0] at ex
    exact distinct ex
  let d := 1-(1-s)*(1-t)
  have dpos : 0<d := by
    have le:=mul_le_mul_of_nonneg_right (show 1-s≤1 by linarith) (sub_nonneg.mpr ut)
    dsimp [d];linarith
  have de : d=(1-s)*t+s := by dsimp [d];ring
  let a:=(1-s)*t/d
  let b:=s/d
  have ab:a+b=1 := by dsimp only [a,b];rw [←add_div,←de,div_self dpos.ne']
  have inside: a • x+b • y∈convexHull ℝ S := (convex_convexHull ℝ _) hx hy
    (div_nonneg (mul_nonneg (sub_nonneg.mpr us) ht) dpos.le) (div_nonneg hs dpos.le) ab
  have point : a • x+b • y=P := by
    have z : P=(1-s) • ((1-t) • P+t • x)+s • y := by nth_rw 1 [ey];rw [←ex]
    have eqn (f : Point→ℝ) (project : ∀ u v : Point, ∀ r w : ℝ, f (r • u+w • v)=r*f u+w*f v) :
        a*f x+b*f y=f P := by
      have e:=congrArg f z
      rw [project,project] at e
      dsimp only [a,b]
      field_simp [dpos.ne']
      dsimp only [d]
      linarith only [e]
    exact Prod.ext (eqn Prod.fst (fun _ _ _ _=>rfl)) (eqn Prod.snd (fun _ _ _ _=>rfl))
  exact out (point ▸ inside)

end MostLikelyDelaunay.HullProbeLabels
