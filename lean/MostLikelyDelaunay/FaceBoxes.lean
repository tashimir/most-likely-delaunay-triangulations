-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.FaceSites
import MostLikelyDelaunay.FreeFaceOpen

namespace MostLikelyDelaunay.FaceBoxes

open GridCurves ProtectedCells CompletionBoxes DiskUnionInterior FaceSites

def kept (C : Finset Center) (o : Center) (r : ℝ) : Prop := o ∈ C ∧ r = 1

noncomputable def sites (S : Finset Point) (d : Center × ℝ) : Finset Point :=
  S.filter (fun p => distanceSq p d.1 = d.2)

def Unwanted (S : Finset Point) (C : Finset Center) (d : Center × ℝ) : Prop :=
  EmptyDisk S d.1 d.2 ∧ 4 ≤ (sites S d).card ∧ ¬kept C d.1 d.2

theorem triple_index (S : Finset Point) (C : Finset Center) :
    ∃ f : {d // Unwanted S C d} → {W // W ∈ S.powersetCard 3}, Function.Injective f := by
  classical
  have triple (d : {d // Unwanted S C d}) :
      ∃ W : {W // W ∈ S.powersetCard 3}, (W : Finset Point) ⊆ sites S d.val := by
    have four := d.property.2.1
    obtain ⟨W,incl,card⟩ := Finset.exists_subset_card_eq (show 3 ≤ (sites S d.val).card by omega)
    exact ⟨⟨W,Finset.mem_powersetCard.mpr ⟨incl.trans (Finset.filter_subset _ _),card⟩⟩,incl⟩
  let f := fun d => (triple d).choose
  have on (d : {d // Unwanted S C d}) {p : Point} (h : p ∈ (f d).val) :
      distanceSq p d.val.1 = d.val.2 := (Finset.mem_filter.mp ((triple d).choose_spec h)).2
  refine ⟨f,?_⟩
  intro d e same
  have eq := congrArg Subtype.val same
  let W := (f d).val
  have card : W.card = 3 := (Finset.mem_powersetCard.mp (f d).property).2
  obtain ⟨a,b,c,ab,ac,bc,shape⟩ := Finset.card_eq_three.mp card
  have hv (p) (hp : p ∈ ({a,b,c} : Finset Point)) : distanceSq p d.val.1 = d.val.2 ∧
      distanceSq p e.val.1 = e.val.2 := by
    have h : p ∈ W := shape.symm ▸ hp
    exact ⟨on d h,on e (eq ▸ h)⟩
  have ha := hv a (by simp)
  have hb := hv b (by simp)
  have hc := hv c (by simp)
  obtain ⟨centres,radii⟩ := same_circle ab ac bc ha.1 hb.1 hc.1 ha.2 hb.2 hc.2
  exact Subtype.ext (Prod.ext centres radii)

theorem free_face_box (S : Finset Point) (C : Finset Center) (sep : Separated C)
    (empty : ∀ c∈C, EmptyDisk S c 1) {d : Center × ℝ} (bad : Unwanted S C d) :
    ∃ b : Box, 0 < b.radius ∧ ∀ x, b.contains x →
      realPoint x ∈ interior (face (sites S d)) ∧ ∀ c∈C, ¬distanceSq x c ≤ 1 := by
  let V := sites S d
  have onCircle : ∀ p ∈ V, distanceSq p d.1 = d.2 := fun _ hp => (Finset.mem_filter.mp hp).2
  have size : 4 ≤ V.card := bad.2.1
  have dim := interior_nonempty (show 3 ≤ V.card by omega) onCircle
  apply FreeFaceOpen.free_insertion C sep isOpen_interior ⟨dim,interior_preconnected V⟩
  intro c hc
  apply outside_each (S := S) (Finset.filter_subset _ _) size d.1 c d.2 1 onCircle
  · intro p hp h; exact le_antisymm h (empty c hc p hp)
  · rintro ⟨same,rfl'⟩; exact bad.2.2 ⟨same ▸ hc,rfl'⟩

theorem finish_in_hull {K : Set Center} (S : Finset Point) (bs : List Box)
    (init : ∀ x∈S, realPoint x ∈ K) (pos : ∀ b∈bs, 0 < b.radius)
    (safe : ∀ b∈bs, ∀ x, b.contains x → realPoint x ∈ K) :
    ∀ x∈finish S bs, realPoint x ∈ K := by
  induction bs generalizing S with
  | nil => exact init
  | cons b bs ih =>
    apply ih _ _ (fun q hq => pos q (.tail _ hq)) (fun q hq => safe q (.tail _ hq))
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | old
    · exact safe b (.head ..) _ (GenericPlacement.select_spec S b.centre (pos b (.head ..))).1
    · exact init x old

theorem complete (S : Finset Point) (C : Finset Center) (sep : Separated C)
    (empty : ∀ c∈C, EmptyDisk S c 1) :
    ∃ bs : List Box, bs.length ≤ S.card.choose 3 ∧
      (let T := finish S bs
       S ⊆ T ∧ T.card = S.card + bs.length ∧ face T = face S ∧
       (∀ c∈C, T.filter (fun p => distanceSq p c ≤ 1) = S.filter (fun p => distanceSq p c ≤ 1)) ∧
       ∀ o r, EmptyDisk T o r → 4 ≤ (sites T (o,r)).card → kept C o r) := by
  classical
  let I := {d // Unwanted S C d}
  obtain ⟨key,inj⟩ := triple_index S C
  let _ : Fintype I := Fintype.ofInjective key inj
  let get := fun i : I => (free_face_box S C sep empty i.property).choose
  have spec (i : I) := (free_face_box S C sep empty i.property).choose_spec
  let bs := (Finset.univ : Finset I).toList.map get
  have fromBox {b : Box} (h : b ∈ bs) : ∃ i : I, get i = b := by
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    exact ⟨i,eq⟩
  have pos : ∀ b∈bs, 0 < b.radius := by
    intro b hb; obtain ⟨i,rfl⟩ := fromBox hb; exact (spec i).1
  let regions := fun c : {z // z ∈ C} => fun x : Point => distanceSq x c.val ≤ 1
  have clear : ∀ b∈bs, ∀ x, b.contains x → ∀ c, ¬regions c x := by
    intro b hb x hx c; obtain ⟨i,rfl⟩ := fromBox hb
    exact ((spec i).2 x hx).2 c.val c.property
  have cover : ∀ o r, EmptyDisk S o r → 4 ≤ (sites S (o,r)).card → ¬kept C o r →
      ∃ b∈bs, ∀ x, b.contains x → distanceSq x o < r := by
    intro o r he hs hu
    let i : I := ⟨(o,r),he,hs,hu⟩
    refine ⟨get i,List.mem_map.mpr ⟨i,by simp,rfl⟩,?_⟩
    intro x hx
    exact inside_disk (sites S (o,r)) o r (fun _ hp => (Finset.mem_filter.mp hp).2) ((spec i).2 x hx).1
  obtain ⟨incl,count,preserve,rem⟩ := CompletionBoxes.complete regions (kept C) S bs pos clear cover
  have card := Fintype.card_le_of_injective key inj
  have small : bs.length ≤ S.card.choose 3 := by simpa [bs] using card
  have finalHull : face (finish S bs) ⊆ face S := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨x,hx,rfl⟩
    apply finish_in_hull S bs (K := face S) _ pos _ x hx
    · exact fun y hy => subset_convexHull ℝ _ ⟨y,hy,rfl⟩
    · intro b hb y hy
      obtain ⟨i,rfl⟩ := fromBox hb
      have inFace := interior_subset ((spec i).2 y hy).1
      apply convexHull_mono (Set.image_mono (show (sites S i.val : Set Point) ⊆ S from
        fun _ h => (Finset.mem_filter.mp h).1)) inFace
  refine ⟨bs,small,incl,count,Set.Subset.antisymm finalHull ?_,fun c hc => preserve ⟨c,hc⟩,rem⟩
  exact convexHull_mono (Set.image_mono incl)

end MostLikelyDelaunay.FaceBoxes
