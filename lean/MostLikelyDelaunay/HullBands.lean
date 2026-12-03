-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullPolygon

namespace MostLikelyDelaunay.HullBands
open IncirclePolynomial HullGeometry HullSupport HullInside HullRoof
open HullChain hiding slope
open HullPolygon

private theorem segmentX {K : Set Point} (cv : Convex ℝ K) {a b : Point} (ha:a∈K) (hb:b∈K)
    (x:ℝ) (ab:a.1<b.1) (l:a.1≤x) (r:x≤b.1) : (x,line a b x)∈K := by
  let t:=(x-a.1)/(b.1-a.1)
  have d:=sub_pos.mpr ab
  have pos : 0≤t := div_nonneg (sub_nonneg.mpr l) d.le
  have one : t≤1 := (div_le_one d).2 (by linarith)
  have h:=cv ha hb (sub_nonneg.mpr one) pos (by ring : 1-t+t=1)
  have ex:t*(b.1-a.1)=x-a.1 := div_mul_cancel₀ _ d.ne'
  have eq : (1-t) • a+t • b=(x,line a b x) := by
    apply Prod.ext
    · change (1-t)*a.1+t*b.1=x; linarith only [ex]
    · change (1-t)*a.2+t*b.2=a.2+((b.2-a.2)/(b.1-a.1))*(x-a.1)
      dsimp only [t];ring
  exact eq ▸ h

private theorem vertical {K : Set Point} (cv : Convex ℝ K) (p : Point) {a b : ℝ}
    (lo : (p.1,a)∈K) (hi : (p.1,b)∈K) (l:a≤p.2) (r:p.2≤b) : p∈K := by
  rcases lt_or_eq_of_le (l.trans r) with e|e
  · let t:=(p.2-a)/(b-a)
    have d:=sub_pos.mpr e
    have pos : 0≤t := div_nonneg (sub_nonneg.mpr l) d.le
    have one : t≤1 := (div_le_one d).2 (by linarith)
    have h:=cv lo hi (sub_nonneg.mpr one) pos (by ring : 1-t+t=1)
    have eq:t*(b-a)=p.2-a := div_mul_cancel₀ _ d.ne'
    have same : (1-t) • (p.1,a)+t • (p.1,b)=p := by
      apply Prod.ext
      · change (1-t)*p.1+t*p.1=p.1;ring
      · change (1-t)*a+t*b=p.2;linarith only [eq]
    exact same ▸ h
  · have same : (p.1,a)=p := Prod.ext rfl (by linarith)
    exact same ▸ lo

noncomputable def triangle (m i : ℕ) (z : Point) : Set Point :=
  convexHull ℝ ({lower m i,lower m (i+1),z}:Set Point)

theorem base_line (m i : ℕ) (p : Point) :
    p.2-line (lower m i) (lower m (i+1)) p.1=height m i p := by
  simp [line,HullChain.slope,height,HullSupport.slope,lower];ring

theorem fibre {m : ℕ} (X : ℕ→Point)
    (hx:∀ i,i<m → |(X i).1-(middle m i).1|≤1/(m+1:ℝ))
    (hy:∀ i,i<m → |(X i).2-(middle m i).2|≤1)
    (i : ℕ) (act:i<m) (p : Point) (l:(lower m i).1≤p.1) (r:p.1≤(lower m (i+1)).1) :
    p∈allSites m X ↔ p∈core m ∨ height m i (X i)<0 ∧ p∈triangle m i (X i) := by
  have M:=monotone X hx hy
  let T:=20*(m:ℝ)^2
  have below (k:ℕ) (hk:k≤2*m) : (chain m X k).2≤T := by
    let j:=k/2
    rcases (show k=2*j ∨ k=2*j+1 by dsimp [j];omega) with eq|eq
    · rw [eq,even]
      have e : j≤m := by omega
      change 20*(j:ℝ)*((j:ℝ)-m)≤20*(m:ℝ)^2
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (by exact_mod_cast e))).trans (by positivity)
    · rw [eq,odd]
      have e : j<m := by omega
      exact (sub_le_self _ (le_max_left _ _)).trans (horizontal_bounds e _ (hx j e) (hy j e)).2.2
  let a:=lower m i
  let b:=lower m (i+1)
  let c:=clipped m i (X i)
  let K:=triangle m i (X i)
  let d:=if p.1≤c.1 then (a,c) else (c,b)
  have pos:=near_x m i (X i) ((hx i act).trans ((div_le_one (by positivity)).2 (by linarith [show 0≤(m:ℝ) by positivity])))
  have ac:a.1<c.1 := by change (lower m i).1<(X i).1;linarith only [pos.1]
  have cb:c.1<b.1 := by change (X i).1<(lower m (i+1)).1;linarith only [pos.2]
  have setup : ∃ k, k<2*m ∧ chain m X k=d.1 ∧ chain m X (k+1)=d.2 ∧
      d.1.1≤p.1 ∧ p.1≤d.2.1 := by
    dsimp only [d]; split
    · next h => exact ⟨2*i,by omega,even _ _ _,odd _ _ _,l,h⟩
    · next h => exact ⟨2*i+1,by omega,odd _ _ _,by rw [show 2*i+1+1=2*(i+1) by omega,even],(le_of_not_ge h),r⟩
  obtain ⟨k,hk,e1,e2,lx,rx⟩:=setup
  have before : (chain m X k).1≤p.1 := e1 ▸ lx
  have after : p.1≤(chain m X (k+1)).1 := e2 ▸ rx
  have slice:=HullChain.slice (chain m X) (2*m) T M.1 M.2 below hk p before after
  rw [e1,e2] at slice
  constructor
  · intro hp
    rw [←polygon X hx hy] at hp
    obtain ⟨above,under⟩:=slice.mp hp
    rcases le_or_gt 0 (height m i p) with inside|outside
    · left
      exact HullInside.vertical act p l (by simpa [lower] using r) inside under
    · right
      have top : p.2≤line a b p.1 := by linarith only [outside,base_line m i p]
      have lo (cv : Convex ℝ K) (aIn:a∈K) (bIn:b∈K) (cIn:c∈K) : (p.1,line d.1 d.2 p.1)∈K := by
        by_cases h:p.1≤c.1
        · simp only [d,ite_eq_left h];exact segmentX cv aIn cIn _ ac l h
        · simp only [d,ite_eq_right h];exact segmentX cv cIn bIn _ cb (le_of_not_ge h) r
      have aa : a∈K := subset_convexHull ℝ _ (by simp [a])
      have bb : b∈K := subset_convexHull ℝ _ (by simp [b])
      have cv : Convex ℝ K := convex_convexHull ..
      have cc : c∈K := by
        rcases le_total (height m i (X i)) 0 with neg|posi
        · have zIn : X i∈K := subset_convexHull ℝ _ (by simp)
          simpa [c,clipped,max_eq_left neg] using zIn
        · have eq : c=(c.1,line a b c.1) := by
            refine Prod.ext rfl ?_
            change c.2=line a b c.1
            have e:=base_line m i c
            change c.2-line a b c.1=height m i (clipped m i (X i)) at e
            rw [clip_height,min_eq_left posi] at e
            linarith
          exact eq ▸ segmentX cv aa bb _ (ac.trans cb) ac.le cb.le
      have triangleIn : p∈K := vertical cv p (lo cv aa bb cc) (segmentX cv aa bb _ (ac.trans cb) l r) above top
      refine ⟨?_,triangleIn⟩
      by_contra! posi
      have sub : ({a,b,X i}:Set Point) ⊆ {z | 0≤height m i z} := by
        rintro z (rfl|rfl|rfl)
        exacts [all_lower m i i,all_lower m i (i+1),posi]
      exact (not_lt_of_ge (convexHull_min sub (halfplane m i) triangleIn)) outside
  · rintro (inside|⟨_,inCap⟩)
    · exact subset_convexHull ℝ _ (Or.inl inside)
    · apply convexHull_min _ (convex_convexHull ..) inCap
      rintro z (rfl|rfl|rfl)
      · exact subset_convexHull ℝ _ (Or.inl (subset_convexHull ℝ _ (Or.inl ⟨i,act.le,rfl⟩)))
      · exact subset_convexHull ℝ _ (Or.inl (subset_convexHull ℝ _ (Or.inl ⟨i+1,act,rfl⟩)))
      · exact subset_convexHull ℝ _ (Or.inr ⟨i,act,rfl⟩)

end MostLikelyDelaunay.HullBands
