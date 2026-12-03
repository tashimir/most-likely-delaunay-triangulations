-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullRoof

namespace MostLikelyDelaunay.HullPolygon
open IncirclePolynomial HullGeometry HullSupport HullInside HullRoof HullChain

noncomputable def allSites (m : ℕ) (X : ℕ→Point) : Set Point :=
  convexHull ℝ (core m ∪ X '' Set.Iio m)

theorem horizontal_bounds {m i : ℕ} (hi:i<m) (p : Point)
    (hx:|p.1-(middle m i).1|≤1/(m+1:ℝ)) (hy:|p.2-(middle m i).2|≤1) :
    20*(i:ℝ)≤p.1 ∧ p.1≤20*((i:ℝ)+1) ∧ p.2≤20*(m:ℝ)^2 := by
  have h:=near_x m i p (hx.trans ((div_le_one (by positivity)).2 (by linarith [show 0≤(m:ℝ) by positivity])))
  have xb : (lower m i).1=20*(i:ℝ) := rfl
  have xc : (lower m (i+1)).1=20*((i:ℝ)+1) := by simp [lower]
  rw [xb,xc] at h
  have l : 0≤(i:ℝ) := by positivity
  have e : (i:ℝ)+1≤m := by exact_mod_cast hi
  have a : (lower m i).2≤0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith : (i:ℝ)-m≤0)
  have b : (lower m (i+1)).2≤0 := by
    simp only [lower,Nat.cast_add,Nat.cast_one]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have mm : (middle m i).2≤0 := by simp only [middle,Prod.snd_add,Prod.smul_snd,smul_eq_mul];linarith
  have mpos : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m by omega)
  exact ⟨by linarith [h.1],by linarith [h.2],by nlinarith [(abs_le.mp hy).2,sq_nonneg ((m:ℝ)-1)]⟩

theorem polygon {m : ℕ} (X : ℕ→Point)
    (hx:∀ i,i<m → |(X i).1-(middle m i).1|≤1/(m+1:ℝ))
    (hy:∀ i,i<m → |(X i).2-(middle m i).2|≤1) :
    closedPolygon (chain m X) (2*m) (20*(m:ℝ)^2)=allSites m X := by
  let T:=20*(m:ℝ)^2
  let K:=closedPolygon (chain m X) (2*m) T
  let H:=allSites m X
  have old (i:ℕ) (hi:i≤m) : lower m i∈K := by
    apply subset_convexHull ℝ _
    exact Or.inl ⟨2*i,(show 2*i≤2*m by omega),even m X i⟩
  have tl : upperLeft m∈K := by
    apply subset_convexHull ℝ _;right;left
    simp [upperLeft,chain,lower,T]
  have tr : upperRight m∈K := by
    apply subset_convexHull ℝ _;right;right
    simp [upperRight,even,lower,T]
  have coreK : core m⊆K := by
    refine convexHull_min ?_ (convex_convexHull ..)
    rintro z (⟨j,hj,rfl⟩|rfl|rfl)
    exacts [old j hj,tl,tr]
  have coreH : core m⊆H := fun _ h=>subset_convexHull ℝ _ (Or.inl h)
  have trueSite {i : ℕ} (hi:i<m) : X i∈H := subset_convexHull ℝ _ (Or.inr ⟨i,hi,rfl⟩)
  have oldH (i:ℕ) (hi:i≤m) : lower m i∈H := coreH (subset_convexHull ℝ _ (Or.inl ⟨i,hi,rfl⟩))
  have clippedH (i : ℕ) (hi:i<m) : clipped m i (X i)∈H := by
    obtain ⟨l,r,t⟩:=horizontal_bounds hi (X i) (hx i hi) (hy i hi)
    rcases le_total (height m i (X i)) 0 with outside|inside
    · simpa [clipped,max_eq_left outside] using trueSite hi
    · apply coreH; apply vertical hi (clipped m i (X i)) l r
      · rw [clip_height,min_eq_left inside]
      · change (X i).2-max 0 _≤T
        exact (sub_le_self _ (le_max_left _ _)).trans t
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ..)
    rintro p (⟨k,hk,rfl⟩|rfl|rfl)
    · change k≤2*m at hk
      let i:=k/2
      rcases (show k=2*i ∨ k=2*i+1 by dsimp [i];omega) with e|e
      · rw [e,even]; exact oldH i (by omega)
      · rw [e,odd]; exact clippedH i (by omega)
    · have inCore : upperLeft m∈core m := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      change ((chain m X 0).1,T)∈H
      simpa [chain,lower,upperLeft,T] using coreH inCore
    · have inCore : upperRight m∈core m := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
      change ((chain m X (2*m)).1,T)∈H
      simpa [even,lower,upperRight,T] using coreH inCore
  · apply convexHull_min _ (convex_convexHull ..)
    rintro p (hp|⟨i,hi,rfl⟩)
    · exact coreK hp
    · change i<m at hi
      rcases le_total 0 (height m i (X i)) with inside|outside
      · exact coreK (near_inward hi _ ((hx i hi).trans ((div_le_one (by positivity)).2
          (by linarith [show 0≤(m:ℝ) by positivity]))) (hy i hi) inside)
      · have inK : chain m X (2*i+1)∈K := subset_convexHull ℝ _ (Or.inl ⟨2*i+1,(show 2*i+1≤2*m by omega),rfl⟩)
        change X i∈K
        simpa [odd,clipped,max_eq_left outside] using inK

end MostLikelyDelaunay.HullPolygon
