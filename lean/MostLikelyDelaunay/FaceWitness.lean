-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.FaceHub
import MostLikelyDelaunay.FaceRay

namespace MostLikelyDelaunay.FaceWitness

open GridCurves ProtectedCells VoronoiSegment

def pairs (cs vs : List Point) := cs.flatMap (fun c => vs.map (fun v => (c,v)))

def accept (cs : List Point) (h : Point) (cv : Point × Point) : Bool :=
  decide ((∀ d ∈ cs.toFinset, 0 ≤ gap cv.1 d h) ∧ 1 < sq cv.2 cv.1)

def pick (cs vs : List Point) (h : Point) : Point :=
  match (pairs cs vs).find? (accept cs h) with
  | none => h
  | some (c,v) => along h v (FaceRay.time cs c h v)

theorem along_interior {V : Finset Point} {h v : Point} {t : ℚ}
    (hi : realPoint h ∈ interior (FaceSites.face V)) (hv : v ∈ V)
    (t0 : 0 ≤ t) (t1 : t < 1) :
    realPoint (along h v t) ∈ interior (FaceSites.face V) := by
  have vert : realPoint v ∈ FaceSites.face V := subset_convexHull ℝ _ ⟨v,hv,rfl⟩
  have mixed := (convex_convexHull ℝ _).combo_interior_self_mem_interior hi vert
    (a:=1-(t:ℝ)) (b:=(t:ℝ)) (by exact_mod_cast sub_pos.mpr t1) (by exact_mod_cast t0) (by ring)
  convert mixed using 1
  congr 1
  apply Prod.ext <;> simp [along,realPoint] <;> ring

theorem pick_spec (cs vs : List Point) (h : Point)
    (hi : realPoint h ∈ interior (FaceSites.face vs.toFinset))
    (fresh : RationalGridInsertion.Fresh (FaceHub.anchors vs.toFinset cs.toFinset) h)
    (sep : ∀ a ∈ cs.toFinset, ∀ b ∈ cs.toFinset, a ≠ b → 4 ≤ sq a b)
    (esc : ∀ c ∈ cs.toFinset, ∃ v ∈ vs.toFinset, 1 < sq v c) :
    realPoint (pick cs vs h) ∈ interior (FaceSites.face vs.toFinset) ∧
    ∀ d ∈ cs.toFinset, 1 < sq (pick cs vs h) d := by
  unfold pick
  cases found : (pairs cs vs).find? (accept cs h) with
  | none =>
    refine ⟨hi,?_⟩
    intro d hd
    obtain ⟨c,hc,minimal⟩ := Finset.exists_min_image cs.toFinset (sq h) ⟨d,hd⟩
    obtain ⟨v,hv,ex⟩ := esc c hc
    have mem : (c,v) ∈ pairs cs vs := by
      exact List.mem_flatMap.mpr ⟨c,List.mem_toFinset.mp hc,List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩⟩
    apply False.elim
    apply List.find?_eq_none.mp found _ mem
    exact decide_eq_true ⟨fun a ha => sub_nonneg.mpr (minimal a ha),ex⟩
  | some cv =>
    obtain ⟨c,v⟩ := cv
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨c',hc',inRow⟩ := List.mem_flatMap.mp mem
    obtain ⟨v',hv',eq⟩ := List.mem_map.mp inRow
    have both : (c',v') = (c,v) := eq
    cases both
    have hc := List.mem_toFinset.mpr hc'
    have hv := List.mem_toFinset.mpr hv'
    have checked : accept cs h (c,v) = true := List.find?_some found
    simp only [accept,decide_eq_true_eq] at checked
    have hg : (∀ d ∈ cs.toFinset, 0 ≤ gap c d h) ∧ 1 < sq v c := checked
    obtain ⟨t0,t1,free⟩ := FaceRay.time_spec cs c h v hc sep hg.1 hg.2
      (fun d hd _ n => FaceHub.transverse fresh hv hc hd n)
    exact ⟨along_interior hi hv t0 t1,free⟩

def witness (cs vs : List Point) (a b c : Point) :=
  pick cs vs (FaceHub.choose vs.toFinset cs.toFinset a b c)

theorem witness_spec (cs vs : List Point) {a b c : Point}
    (ha : a ∈ vs.toFinset) (hb : b ∈ vs.toFinset) (hc : c ∈ vs.toFinset) (pos : 0 < orient a b c)
    (S : Finset Point) (sub : vs.toFinset ⊆ S) (four : 4 ≤ vs.toFinset.card)
    (o : Center) (r : ℝ) (onCircle : ∀ v ∈ vs.toFinset, distanceSq v o = r)
    (sep : ∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v)
    (boundary : ∀ d ∈ cs.toFinset, ∀ p ∈ S, sq p d ≤ 1 → sq p d = 1)
    (bad : ∀ d ∈ cs.toFinset, ¬(o = realPoint d ∧ r = 1)) :
    let x := witness cs vs a b c
    realPoint x ∈ interior (FaceSites.face vs.toFinset) ∧ distanceSq x o < r ∧
      ∀ d ∈ cs.toFinset, 1 < sq x d := by
  have cast (p d : Point) : (sq p d : ℝ) = distanceSq p (realPoint d) := by
    simp [VoronoiSegment.sq,distanceSq,LocalCircumdisk.sqdist,IncirclePolynomial.normSq,realPoint]
  obtain ⟨hi,fresh⟩ := FaceHub.select_of_ccw cs.toFinset ha hb hc pos
  obtain ⟨inside,clear⟩ := pick_spec cs vs _ hi fresh sep (by
    intro d hd
    obtain ⟨v,hv,out⟩ := FaceSites.outside_vertex sub four o (realPoint d) r 1 onCircle
      (fun p hp le => by rw [←cast] at le ⊢; exact_mod_cast boundary d hd p hp (by exact_mod_cast le)) (bad d hd)
    rw [←cast] at out
    exact ⟨v,hv,by exact_mod_cast out⟩)
  exact ⟨inside,FaceSites.inside_disk _ o r onCircle inside,clear⟩

end MostLikelyDelaunay.FaceWitness
