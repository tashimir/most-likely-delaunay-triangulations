-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankIncidence

namespace MostLikelyDelaunay.RankPlanes
open IncirclePolynomial StabilityFaces StabilityGeneric TypeClassifier RankOrbit
open Reduction RankIncidence

noncomputable def plane (a b c x : Point) :=
  normSq x-height a b x+(height a b c/orient a b c)*orient a b x

noncomputable def dist2 (a b : Point) :=(a.1-b.1)^2+(a.2-b.2)^2

theorem cyclic (a b c x : Point) (nz:orient a b c≠0) : plane a b c x=plane b c a x :=by
  have cyc:orient b c a=orient a b c :=by unfold orient;ring
  unfold plane
  rw [cyc]
  field_simp
  unfold height orient normSq
  ring

theorem excess (a b c x : Point) (nz : orient a b c≠0) :
    plane a b c x-normSq x =
      (orient b c x/orient a b c)*dist2 a x +
      (orient c a x/orient a b c)*dist2 b x +
      (orient a b x/orient a b c)*dist2 c x :=by
  unfold plane
  field_simp
  unfold height dist2 orient
  ring

theorem separates (a b c x : Point) (nz : orient a b c≠0) (below : plane a b c x<normSq x) :
    orient a b x/orient a b c<0 ∨ orient b c x/orient b c a<0 ∨ orient c a x/orient c a b<0 :=by
  have cyc:orient b c a=orient a b c :=by unfold orient;ring
  have cyc':orient c a b=orient a b c :=by unfold orient;ring
  rw [cyc,cyc']
  by_contra! h
  have pos (p : Point) : 0≤dist2 p x :=add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [excess a b c x nz,below,mul_nonneg h.1 (pos c),mul_nonneg h.2.1 (pos a),
    mul_nonneg h.2.2 (pos b)]

theorem deficit {n : ℕ} {p : Fin n→Point} {F : Faces n} (h : classify p=some F)
    {u v w j : Fin n} (face:third F u v w) (uj:u≠j) (vj:v≠j) (wj:w≠j) :
    plane (p u) (p v) (p w) (p j)<normSq (p j) :=by
  obtain ⟨⟨nc,ns⟩,eqn⟩:=sites_of_face h
  obtain ⟨uv,uw,vw⟩:=distinct_of_third h face
  have aw:=nc u v w uv uw vw
  have inc:=ns u v w j uv uw uj vw vj wj
  have bound:=(empty_iff p aw).1 ((triangle_iff p aw).1 (eqn ▸ face)) j
  have strict : (height (p u) (p v) (p w)/area p u v w)*area p u v j ≠ height (p u) (p v) (p j) :=by
    intro eq0
    apply inc
    change incircle _ _ _ _=0
    rw [identity]
    change _ * area p u v j - _*area p u v w=0
    field_simp at eq0
    linarith
  exact (show _ from by unfold plane; change normSq _-_+(_/area p u v w)*area p u v j < normSq _; linarith [lt_of_le_of_ne bound strict])

theorem import_plane (a b c d x : Point) (nz₁ : orient a b c≠0) (nz₂ : orient a b d≠0) :
    plane a b d x-plane a b c x =
      (orient a b x/orient a b d)*(normSq d-plane a b c d) :=by
  unfold plane
  field_simp
  ring

end MostLikelyDelaunay.RankPlanes
