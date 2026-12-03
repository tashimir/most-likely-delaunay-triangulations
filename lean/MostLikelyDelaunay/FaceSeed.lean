-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.FaceHub

namespace MostLikelyDelaunay.FaceSeed

open GridCurves ProtectedCells

def triples (vs : List Point) : List (Point × Point × Point) :=
  vs.flatMap fun a => vs.flatMap fun b => vs.map fun c => (a,b,c)

def triangle? (vs : List Point) : Option (Point × Point × Point) :=
  (triples vs).find? fun t => decide (0 < orient t.1 t.2.1 t.2.2)

def hub? (vs cs : List Point) : Option Point :=
  (triangle? vs).map fun t => FaceHub.choose vs.toFinset cs.toFinset t.1 t.2.1 t.2.2

theorem mem_triples (vs : List Point) (a b c : Point) :
    (a,b,c) ∈ triples vs ↔ a ∈ vs ∧ b ∈ vs ∧ c ∈ vs := by
  constructor
  · intro mem
    obtain ⟨x,hx,others⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,hy,last⟩ := List.mem_flatMap.mp others
    obtain ⟨z,hz,e⟩ := List.mem_map.mp last
    change (x,y,z) = (a,b,c) at e
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    exact ⟨hx,hy,hz⟩
  · rintro ⟨ha,hb,hc⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩

theorem triple_count (vs : List Point) : (triples vs).length = vs.length^3 := by
  simp [triples,List.length_flatMap,pow_succ,Nat.mul_assoc]

theorem triangle_spec (vs : List Point) {o : Center} {r : ℝ}
    (three : 3 ≤ vs.toFinset.card) (onCircle : ∀ v ∈ vs.toFinset, distanceSq v o = r) :
    ∃ t, triangle? vs = some t ∧ t.1 ∈ vs.toFinset ∧ t.2.1 ∈ vs.toFinset ∧
      t.2.2 ∈ vs.toFinset ∧ 0 < orient t.1 t.2.1 t.2.2 := by
  cases found : triangle? vs with
  | none =>
    obtain ⟨W,sub,card⟩ := Finset.exists_subset_card_eq three
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp card
    have ha := sub (show a ∈ ({a,b,c} : Finset Point) by simp)
    have hb := sub (show b ∈ ({a,b,c} : Finset Point) by simp)
    have hc := sub (show c ∈ ({a,b,c} : Finset Point) by simp)
    have nz := distinct_on_circle (onCircle a ha) (onCircle b hb) (onCircle c hc) ab ac bc
    have none := List.find?_eq_none.mp found
    have contradiction (x y : Point) (hx : x ∈ vs.toFinset) (hy : y ∈ vs.toFinset)
        (pos : 0 < orient x y c) : False :=
      none (x,y,c) ((mem_triples ..).2 ⟨List.mem_toFinset.mp hx,List.mem_toFinset.mp hy,List.mem_toFinset.mp hc⟩)
        (decide_eq_true pos)
    rcases lt_or_gt_of_ne nz with neg | pos
    · have flip : orient b a c = -orient a b c := by unfold orient; ring
      exact (contradiction b a hb ha (flip ▸ neg_pos.mpr neg)).elim
    · exact (contradiction a b ha hb pos).elim
  | some t =>
    obtain ⟨a,b,c⟩ := t
    have mem := (mem_triples vs a b c).1 (List.mem_of_find?_eq_some found)
    have sign := List.find?_some (p := fun t : Point × Point × Point => decide (0 < orient t.1 t.2.1 t.2.2)) found
    exact ⟨(a,b,c),rfl,List.mem_toFinset.mpr mem.1,List.mem_toFinset.mpr mem.2.1,
      List.mem_toFinset.mpr mem.2.2,of_decide_eq_true sign⟩

theorem hub_spec (vs cs : List Point) {o : Center} {r : ℝ}
    (three : 3 ≤ vs.toFinset.card) (onCircle : ∀ v ∈ vs.toFinset, distanceSq v o = r) :
    ∃ h, hub? vs cs = some h ∧ realPoint h ∈ interior (FaceSites.face vs.toFinset) ∧
      RationalGridInsertion.Fresh (FaceHub.anchors vs.toFinset cs.toFinset) h := by
  obtain ⟨⟨a,b,c⟩,found,ha,hb,hc,pos⟩ := triangle_spec vs three onCircle
  exact ⟨_,by simp [hub?,found],FaceHub.select_of_ccw cs.toFinset ha hb hc pos⟩

end MostLikelyDelaunay.FaceSeed
