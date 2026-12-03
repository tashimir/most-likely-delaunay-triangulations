-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.FaceSites
import MostLikelyDelaunay.VoronoiSegment
import MostLikelyDelaunay.RationalClearance

namespace MostLikelyDelaunay.FaceHub

open GridCurves ProtectedCells RationalClearance

def anchors (V C : Finset Point) : Finset Point :=
  V ∪ ((C ×ˢ C).image (fun cd => VoronoiSegment.mid cd.1 cd.2))

def centroid (a b c : Point) : Point := ((a.1+b.1+c.1)/3,(a.2+b.2+c.2)/3)

def sides (a b c : Point) : List Constraint := [.leftOf a b,.leftOf b c,.leftOf c a]

def choose (V C : Finset Point) (a b c : Point) : Point :=
  GenericPlacement.select (anchors V C) (centroid a b c) (makeBox (centroid a b c) (sides a b c)).radius

theorem anchor_count (V C : Finset Point) : (anchors V C).card ≤ V.card + C.card^2 := by
  unfold anchors
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add_left
  simpa only [Finset.card_product,pow_two] using
    (Finset.card_image_le : ((C ×ˢ C).image (fun cd => VoronoiSegment.mid cd.1 cd.2)).card ≤ (C ×ˢ C).card)

theorem candidate_budget (V C : Finset Point) (p : Point) (δ : ℚ) :
    (InsertionBox.candidates p δ (GenericPlacement.width (anchors V C))).length ≤
      ((V.card + C.card^2)^3 + 1)^2 := by
  have bound := anchor_count V C
  rw [InsertionBox.candidate_count,← pow_two]
  unfold GenericPlacement.width
  gcongr

theorem choose_sides (V C : Finset Point) {a b c : Point} (pos : 0 < orient a b c) :
    let h := choose V C a b c
    (∀ g ∈ sides a b c, 0 < value g h) ∧ RationalGridInsertion.Fresh (anchors V C) h := by
  let p := centroid a b c
  let gs := sides a b c
  have third : 0 < orient a b c / 3 := div_pos pos (by norm_num)
  have eqs : orient a b p = orient a b c / 3 ∧ orient b c p = orient a b c / 3 ∧
      orient c a p = orient a b c / 3 := by
    dsimp [p,centroid,orient]
    exact ⟨by ring,by ring,by ring⟩
  have good : ∀ g ∈ gs, 0 < value g p := by
    intro g member
    simp only [gs,sides,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact third.trans_eq eqs.1.symm
    · exact third.trans_eq eqs.2.1.symm
    · exact third.trans_eq eqs.2.2.symm
  obtain ⟨rad,keep⟩ := preserves p gs good
  let h := choose V C a b c
  obtain ⟨box,fresh⟩ := GenericPlacement.select_spec (anchors V C) p rad
  exact ⟨keep h box,fresh⟩

theorem interior_of_sides {V : Finset Point} {a b c h : Point} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (signs : ∀ g ∈ sides a b c, 0 < value g h) : realPoint h ∈ interior (FaceSites.face V) := by
  have vertex {v : Point} (hv : v ∈ V) : realPoint v ∈ FaceSites.face V :=
    subset_convexHull ℝ _ ⟨v,hv,rfl⟩
  apply FaceSites.triangle_interior (convex_convexHull ℝ _) _ _ _ (vertex ha) (vertex hb) (vertex hc)
  rw [orient_real,orient_real,orient_real]
  exact ⟨by exact_mod_cast (signs (.leftOf a b) (by simp [sides]) : 0 < orient a b h),
    by exact_mod_cast (signs (.leftOf b c) (by simp [sides]) : 0 < orient b c h),
    by exact_mod_cast (signs (.leftOf c a) (by simp [sides]) : 0 < orient c a h)⟩

theorem select_of_ccw {V : Finset Point} (C : Finset Point) {a b c : Point}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (pos : 0 < orient a b c) :
    let h := choose V C a b c
    realPoint h ∈ interior (FaceSites.face V) ∧ RationalGridInsertion.Fresh (anchors V C) h := by
  obtain ⟨signs,fresh⟩ := choose_sides V C pos
  exact ⟨interior_of_sides ha hb hc signs,fresh⟩

theorem hub_box {V : Finset Point} (C : Finset Point) {a b c : Point}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (pos : 0 < orient a b c) :
    let b₀ := makeBox (choose V C a b c) (sides a b c)
    0 < b₀.radius ∧ ∀ x, b₀.contains x → realPoint x ∈ interior (FaceSites.face V) := by
  have valid := preserves _ _ (choose_sides V C pos).1
  exact ⟨valid.1,fun x mem => interior_of_sides ha hb hc (valid.2 x mem)⟩

theorem transverse {V C : Finset Point} {h v c d : Point} (fresh : RationalGridInsertion.Fresh (anchors V C) h)
    (hv : v ∈ V) (hc : c ∈ C) (hd : d ∈ C) (ne : v ≠ VoronoiSegment.mid c d) :
    orient v (VoronoiSegment.mid c d) h ≠ 0 := by
  apply fresh.2.1 _ (Finset.mem_union_left _ hv) _ _ ne
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨(c,d),Finset.mem_product.mpr ⟨hc,hd⟩,rfl⟩

theorem exists_of_circle (V C : Finset Point) {o : Center} {r : ℝ}
    (three : 3 ≤ V.card) (onCircle : ∀ v ∈ V, distanceSq v o = r) :
    ∃ h : Point, realPoint h ∈ interior (FaceSites.face V) ∧ RationalGridInsertion.Fresh (anchors V C) h := by
  obtain ⟨W,sub,card⟩ := Finset.exists_subset_card_eq three
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp card
  have ha := sub (show a ∈ ({a,b,c} : Finset Point) by simp)
  have hb := sub (show b ∈ ({a,b,c} : Finset Point) by simp)
  have hc := sub (show c ∈ ({a,b,c} : Finset Point) by simp)
  have nz := distinct_on_circle (onCircle a ha) (onCircle b hb) (onCircle c hc) ab ac bc
  rcases lt_or_gt_of_ne nz with neg | pos
  · have flip : orient b a c = -orient a b c := by unfold orient; ring
    exact ⟨choose V C b a c,select_of_ccw C hb ha hc (flip ▸ neg_pos.mpr neg)⟩
  · exact ⟨choose V C a b c,select_of_ccw C ha hb hc pos⟩

end MostLikelyDelaunay.FaceHub
