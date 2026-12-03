-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullBands

namespace MostLikelyDelaunay.HullUnion
open IncirclePolynomial HullGeometry HullSupport HullInside HullRoof
open HullChain hiding slope
open HullPolygon HullBands

private theorem slab (l r : ℝ) : Convex ℝ {p:Point | l≤p.1 ∧ p.1≤r} := by
  intro p hp q hq t u ht hu one
  obtain ⟨lp,rp⟩:=hp;obtain ⟨lq,rq⟩:=hq
  change l≤t*p.1+u*q.1 ∧ t*p.1+u*q.1≤r
  constructor
  · calc l = t*l+u*l := by rw [←add_mul,one,one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left lp ht) (mul_le_mul_of_nonneg_left lq hu)
  · calc _ ≤ t*r+u*r := add_le_add (mul_le_mul_of_nonneg_left rp ht) (mul_le_mul_of_nonneg_left rq hu)
         _ = r := by rw [←add_mul,one,one_mul]

theorem triangle_strip (m i : ℕ) (x : Point)
    (left:20*(i:ℝ)≤x.1) (right:x.1≤20*((i:ℝ)+1)) {p : Point} (hp:p∈triangle m i x) :
    20*(i:ℝ)≤p.1 ∧ p.1≤20*((i:ℝ)+1) := by
  apply convexHull_min _ (slab _ _) hp
  rintro z (rfl|rfl|rfl)
  · change 20*(i:ℝ)≤20*i ∧ 20*(i:ℝ)≤20*(i+1);constructor <;> linarith
  · simp [lower]
  · exact ⟨left,right⟩

theorem triangle_side (m i : ℕ) (x : Point) (out:height m i x≤0)
    {p : Point} (hp : p∈triangle m i x) : height m i p≤0 := by
  have cv : Convex ℝ {p | height m i p≤0} := by
    intro p hp q hq t u ht hu one
    change height m i (t • p+u • q)≤0
    rw [blend _ _ _ _ one];exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht hp) (mul_nonpos_of_nonneg_of_nonpos hu hq)
  apply convexHull_min _ cv hp
  rintro z (rfl|rfl|rfl)
  · simp [lower_value]
  · change height m i (lower m (i+1))≤0;rw [lower_value];push_cast;linarith
  · exact out

private theorem find_edge {m : ℕ} (hm:0<m) {u : ℝ} (pos:0≤u) (bound:u≤20*m) :
    ∃ i,i<m ∧ 20*(i:ℝ)≤u ∧ u≤20*((i:ℝ)+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases le : u≤20*(m:ℝ)
    · by_cases z:m=0
      · subst m;exact ⟨0,by decide,by simpa using pos,by norm_num at le ⊢;linarith⟩
      · obtain ⟨i,hi,h⟩:=ih (Nat.pos_of_ne_zero z) le
        exact ⟨i,by omega,h⟩
    · exact ⟨m,by omega,(le_of_not_ge le),by simpa using bound⟩

theorem region {m : ℕ} (hm:0<m) (X : ℕ→Point)
    (hx:∀ i,i<m → |(X i).1-(middle m i).1|≤1/(m+1:ℝ))
    (hy:∀ i,i<m → |(X i).2-(middle m i).2|≤1) :
    allSites m X = core m ∪ ⋃ (i : Fin m) (_:height m i (X i)<0), triangle m i (X i) := by
  have width : core m⊆{p:Point | 0≤p.1 ∧ p.1≤20*(m:ℝ)} := by
    apply convexHull_min _ (slab _ _)
    rintro z (⟨j,le,rfl⟩|rfl|rfl)
    · change 0≤20*(j:ℝ) ∧ 20*(j:ℝ)≤20*m
      constructor
      · positivity
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by norm_num)
    · change 0≤(0:ℝ) ∧ 0≤20*(m:ℝ);constructor <;> positivity
    · change 0≤20*(m:ℝ) ∧ 20*(m:ℝ)≤20*m;exact ⟨by positivity,le_rfl⟩
  have allWidth : allSites m X⊆{p:Point | 0≤p.1 ∧ p.1≤20*(m:ℝ)} := by
    apply convexHull_min _ (slab _ _)
    rintro p (h|⟨i,hi,rfl⟩)
    · exact width h
    · have v:=horizontal_bounds hi (X i) (hx _ hi) (hy _ hi)
      have e : (i:ℝ)+1≤m := by exact_mod_cast hi
      exact ⟨(show 0≤20*(i:ℝ) by positivity).trans v.1,by linarith only [v.2.1,e]⟩
  ext p
  constructor
  · intro hp
    obtain ⟨l,r⟩:=allWidth hp
    obtain ⟨i,hi,lo,up⟩:=find_edge hm l r
    have slice:=fibre X hx hy i hi p lo (by simpa [lower] using up)
    rcases slice.mp hp with core|⟨out,inCap⟩
    · exact Or.inl core
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i,hi⟩,Set.mem_iUnion.mpr ⟨out,inCap⟩⟩)
  · rintro (h|h)
    · exact subset_convexHull ℝ _ (Or.inl h)
    · obtain ⟨i,h⟩:=Set.mem_iUnion.mp h
      obtain ⟨out,inCap⟩:=Set.mem_iUnion.mp h
      have v:=horizontal_bounds i.isLt _ (hx _ i.isLt) (hy _ i.isLt)
      obtain ⟨l,r⟩:=triangle_strip m i _ v.1 v.2.1 inCap
      apply (fibre X hx hy i i.isLt p l (by simpa [lower] using r)).2
      exact Or.inr ⟨out,inCap⟩

end MostLikelyDelaunay.HullUnion
