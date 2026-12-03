-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.GuardTriangle
import MostLikelyDelaunay.ProtectedCells
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.PathConnected

namespace MostLikelyDelaunay.FaceSites

open GridCurves ProtectedCells

noncomputable def face (V : Finset Point) : Set Center :=
  convexHull ℝ (realPoint '' (V : Set Point))

private theorem vertex {V : Finset Point} {a : Point} (ha : a ∈ V) : realPoint a ∈ face V :=
  subset_convexHull ℝ _ ⟨a,ha,rfl⟩

theorem triangle_interior {K : Set Center} (conv : Convex ℝ K) (a b c : Center)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) {x : Center}
    (strict : 0 < IncirclePolynomial.orient a b x ∧ 0 < IncirclePolynomial.orient b c x ∧
      0 < IncirclePolynomial.orient c a x) : x ∈ interior K := by
  let O := IncirclePolynomial.orient
  let U : Set Center := {x | 0 < O a b x ∧ 0 < O b c x ∧ 0 < O c a x}
  have continuousO (p q : Center) : Continuous (fun x : Center => O p q x) := by
    unfold O IncirclePolynomial.orient
    fun_prop
  have op : IsOpen U := (isOpen_lt continuous_const (continuousO a b)).inter
    ((isOpen_lt continuous_const (continuousO b c)).inter (isOpen_lt continuous_const (continuousO c a)))
  have incl : U ⊆ K := by
    intro p hp
    obtain ⟨_,u,v,w,hu,hv,hw,one,px,py⟩ := GuardTriangle.barycentric a b c p hp
    have norm := add_pos hv hw
    have pairSum : v/(v+w)+w/(v+w)=1 := by rw [← add_div,div_self norm.ne']
    have line := conv hb hc (div_pos hv norm).le (div_pos hw norm).le pairSum
    have mix := conv ha line hu.le norm.le (by linarith only [one] : u+(v+w)=1)
    have coord (s t : ℝ) : (v+w)*(v/(v+w)*s+w/(v+w)*t)=v*s+w*t := by field_simp [norm.ne']
    convert mix using 2
    apply Prod.ext
    · change p.1 = u*a.1 + (v+w)*(v/(v+w)*b.1+w/(v+w)*c.1)
      rw [coord]; linarith only [px]
    · change p.2 = u*a.2 + (v+w)*(v/(v+w)*b.2+w/(v+w)*c.2)
      rw [coord]; linarith only [py]
  exact interior_maximal incl op strict

private theorem triangle_open {K : Set Center} (conv : Convex ℝ K) (a b c : Center)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (pos : 0 < IncirclePolynomial.orient a b c) :
    (interior K).Nonempty := by
  let O := IncirclePolynomial.orient
  let p : Center := ((a.1+b.1+c.1)/3,(a.2+b.2+c.2)/3)
  have unit : 0 < O a b c / 3 := div_pos pos (by norm_num)
  have eqs : O a b p = O a b c / 3 ∧ O b c p = O a b c / 3 ∧ O c a p = O a b c / 3 := by
    dsimp [O,IncirclePolynomial.orient,p]
    exact ⟨by ring,by ring,by ring⟩
  exact ⟨p,triangle_interior conv a b c ha hb hc ⟨unit.trans_eq eqs.1.symm,unit.trans_eq eqs.2.1.symm,unit.trans_eq eqs.2.2.symm⟩⟩

theorem nonempty_of_triangle {V : Finset Point} {a b c : Point}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hn : orient a b c ≠ 0) : (interior (face V)).Nonempty := by
  have nz : IncirclePolynomial.orient (realPoint a) (realPoint b) (realPoint c) ≠ 0 := by
    rw [orient_real]; exact_mod_cast hn
  rcases lt_or_gt_of_ne nz with neg | pos
  · apply triangle_open (convex_convexHull ℝ _) _ _ _ (vertex hb) (vertex ha) (vertex hc)
    have flip : IncirclePolynomial.orient (realPoint b) (realPoint a) (realPoint c) =
      -IncirclePolynomial.orient (realPoint a) (realPoint b) (realPoint c) := by unfold IncirclePolynomial.orient; ring
    rwa [flip,neg_pos]
  · exact triangle_open (convex_convexHull ℝ _) _ _ _ (vertex ha) (vertex hb) (vertex hc) pos

theorem interior_nonempty {V : Finset Point} {o : Center} {r : ℝ} (size : 3 ≤ V.card)
    (onCircle : ∀ p ∈ V, distanceSq p o = r) : (interior (face V)).Nonempty := by
  obtain ⟨W,sub,card⟩ := Finset.exists_subset_card_eq size
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp card
  have aV := sub (show a ∈ ({a,b,c} : Finset Point) by simp)
  have bV := sub (show b ∈ ({a,b,c} : Finset Point) by simp)
  have cV := sub (show c ∈ ({a,b,c} : Finset Point) by simp)
  exact nonempty_of_triangle aV bV cV (distinct_on_circle (onCircle a aV) (onCircle b bV) (onCircle c cV) ab ac bc)

theorem interior_preconnected (V : Finset Point) : IsPreconnected (interior (face V)) :=
  ((convex_convexHull ℝ _).interior).isPreconnected

theorem vertices_of_interior_subset (V : Finset Point) {D : Set Center} (closed : IsClosed D)
    (dim : (interior (face V)).Nonempty) (h : interior (face V) ⊆ D) :
    ∀ p ∈ V, realPoint p ∈ D := by
  have eq := (convex_convexHull ℝ (realPoint '' (V : Set Point))).closure_interior_eq_closure_of_nonempty_interior dim
  have all := closure_minimal h closed
  change closure (interior (face V)) = closure (face V) at eq
  rw [eq] at all
  exact fun _ hp => all (subset_closure (vertex hp))

theorem not_in_cell {S V : Finset Point} (sub : V ⊆ S) (size : 4 ≤ V.card) (D : Set Center)
    [DecidablePred fun p : Point => realPoint p ∈ D] (closed : IsClosed D)
    (four : (S.filter (fun p => realPoint p ∈ D)).card ≤ 4)
    (unwanted : V ≠ S.filter (fun p => realPoint p ∈ D)) (dim : (interior (face V)).Nonempty) :
    ¬interior (face V) ⊆ D := by
  intro h
  have incl : V ⊆ S.filter (fun p => realPoint p ∈ D) := fun p hp =>
    Finset.mem_filter.mpr ⟨sub hp,vertices_of_interior_subset V closed dim h p hp⟩
  exact unwanted (Finset.eq_of_subset_of_card_le incl (four.trans size))

private theorem convex_disk (o : Center) (r : ℝ) :
    Convex ℝ {p : Center | LocalCircumdisk.sqdist p o ≤ r} := by
  intro x hx y hy u v hu hv one
  change LocalCircumdisk.sqdist x o ≤ r at hx
  change LocalCircumdisk.sqdist y o ≤ r at hy
  change LocalCircumdisk.sqdist (u • x + v • y) o ≤ r
  have mix : LocalCircumdisk.sqdist (u • x + v • y) o =
      u*LocalCircumdisk.sqdist x o + v*LocalCircumdisk.sqdist y o - u*v*LocalCircumdisk.sqdist x y := by
    rw [show v=1-u by linarith only [one]]
    simp only [LocalCircumdisk.sqdist,IncirclePolynomial.normSq,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hxy : 0 ≤ LocalCircumdisk.sqdist x y := by unfold LocalCircumdisk.sqdist IncirclePolynomial.normSq; positivity
  rw [mix]
  calc
    _ ≤ u*LocalCircumdisk.sqdist x o + v*LocalCircumdisk.sqdist y o := sub_le_self _ (mul_nonneg (mul_nonneg hu hv) hxy)
    _ ≤ u*r + v*r := add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _ = r := by rw [← add_mul,one,one_mul]

theorem inside_disk (V : Finset Point) (o : Center) (r : ℝ)
    (onCircle : ∀ p ∈ V, distanceSq p o = r) :
    interior (face V) ⊆ {x : Center | LocalCircumdisk.sqdist x o < r} := by
  have hull : face V ⊆ {p : Center | LocalCircumdisk.sqdist p o ≤ r} := by
    apply convexHull_min _ (convex_disk o r)
    rintro _ ⟨p,hp,rfl⟩
    exact (onCircle p hp).le
  intro p hp
  obtain ⟨ε,positive,ball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let e := ε/2
  have h : 0 < e := by dsimp [e]; linarith
  have small : e < ε := by dsimp [e]; linarith
  have shift (t : ℝ) (ht : |t| < ε) : LocalCircumdisk.sqdist (p.1+t,p.2) o ≤ r := by
    apply hull (interior_subset (ball ?_))
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simp only [Real.dist_eq,add_sub_cancel_left,sub_self,abs_zero]
    exact ⟨ht,positive⟩
  have plus := shift e (by rwa [abs_of_pos h])
  have minus := shift (-e) (by rwa [abs_neg,abs_of_pos h])
  change LocalCircumdisk.sqdist p o < r
  simp only [LocalCircumdisk.sqdist,IncirclePolynomial.normSq,Prod.fst_sub,Prod.snd_sub] at plus minus ⊢
  nlinarith only [plus,minus,sq_pos_of_pos h]

theorem same_circle {a b c : Point} {o z : Center} {r s : ℝ}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : distanceSq a o = r) (hb : distanceSq b o = r) (hc : distanceSq c o = r)
    (ka : distanceSq a z = s) (kb : distanceSq b z = s) (kc : distanceSq c z = s) :
    o = z ∧ r = s := by
  have nz : IncirclePolynomial.orient (realPoint a) (realPoint b) (realPoint c) ≠ 0 := by
    rw [orient_real]; exact_mod_cast distinct_on_circle ha hb hc ab ac bc
  have power (x : Center) : r-LocalCircumdisk.sqdist x o = s-LocalCircumdisk.sqdist x z :=
    mul_left_cancel₀ nz ((LocalCircumdisk.circle_power _ _ _ x _ ha hb hc).symm.trans
      (LocalCircumdisk.circle_power _ _ _ x _ ka kb kc))
  have p₁ := power o
  have p₂ := power z
  change r - ((o.1-o.1)^2 + (o.2-o.2)^2) = s - ((o.1-z.1)^2 + (o.2-z.2)^2) at p₁
  change r - ((z.1-o.1)^2 + (z.2-o.2)^2) = s - ((z.1-z.1)^2 + (z.2-z.2)^2) at p₂
  have zx : (o.1-z.1)^2 = 0 := by nlinarith only [p₁,p₂,sq_nonneg (o.2-z.2),sq_nonneg (o.1-z.1)]
  have zy : (o.2-z.2)^2 = 0 := by nlinarith only [p₁,p₂,zx]
  have ox := sub_eq_zero.mp (sq_eq_zero_iff.mp zx)
  have oy := sub_eq_zero.mp (sq_eq_zero_iff.mp zy)
  have oz := Prod.ext ox oy
  exact ⟨oz,ha.symm.trans (oz ▸ ka)⟩

theorem outside_each {S V : Finset Point} (sub : V ⊆ S) (four : 4 ≤ V.card) (o z : Center) (r s : ℝ)
    (onCircle : ∀ p ∈ V, distanceSq p o = r)
    (boundary : ∀ p ∈ S, distanceSq p z ≤ s → distanceSq p z = s)
    (different : ¬(o = z ∧ r = s)) :
    ¬interior (face V) ⊆ {p : Center | LocalCircumdisk.sqdist p z ≤ s} := by
  classical
  let D := {p : Center | LocalCircumdisk.sqdist p z ≤ s}
  have closed : IsClosed D := by
    apply isClosed_le _ continuous_const
    unfold LocalCircumdisk.sqdist IncirclePolynomial.normSq
    fun_prop
  intro inside
  have three : 3 ≤ V.card := by omega
  have incl := vertices_of_interior_subset V closed (interior_nonempty three onCircle) inside
  have equal (p) (hp : p ∈ V) : distanceSq p z = s :=
    boundary p (sub hp) (incl p hp)
  obtain ⟨W,hW,cW⟩ := Finset.exists_subset_card_eq three
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp cW
  have aV := hW (show a ∈ ({a,b,c}:Finset Point) by simp)
  have bV := hW (show b ∈ ({a,b,c}:Finset Point) by simp)
  have cV := hW (show c ∈ ({a,b,c}:Finset Point) by simp)
  exact different (same_circle ab ac bc (onCircle a aV) (onCircle b bV) (onCircle c cV)
    (equal a aV) (equal b bV) (equal c cV))

theorem outside_vertex {S V : Finset Point} (sub : V ⊆ S) (four : 4 ≤ V.card) (o z : Center) (r s : ℝ)
    (onCircle : ∀ p ∈ V, distanceSq p o = r)
    (boundary : ∀ p ∈ S, distanceSq p z ≤ s → distanceSq p z = s)
    (different : ¬(o = z ∧ r = s)) : ∃ v ∈ V, s < distanceSq v z := by
  by_contra! all
  apply outside_each sub four o z r s onCircle boundary different
  apply Set.Subset.trans interior_subset
  apply convexHull_min _ (convex_disk z s)
  rintro _ ⟨p,hp,rfl⟩
  exact all p hp

end MostLikelyDelaunay.FaceSites
