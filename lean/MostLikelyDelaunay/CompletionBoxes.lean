-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.ProtectedCells
import MostLikelyDelaunay.GenericPlacement

namespace MostLikelyDelaunay.CompletionBoxes

open GridCurves ProtectedCells

structure Box where
  centre : Point
  radius : ℚ

def Box.contains (b : Box) (x : Point) : Prop := InsertionBox.inside b.centre x b.radius

def finish (S : Finset Point) : List Box → Finset Point
  | [] => S
  | b::bs => finish (insert (GenericPlacement.select S b.centre b.radius) S) bs

theorem in_each_box {A : Type*} (protectedRegion : A → Point → Prop) (S : Finset Point)
    (bs : List Box) (positive : ∀ b ∈ bs, 0<b.radius)
    (clear : ∀ b ∈ bs, ∀ x, b.contains x → ∀ a, ¬protectedRegion a x) :
    let T := finish S bs
    Insertions protectedRegion S T ∧ T.card = S.card + bs.length ∧
      ∀ b ∈ bs, ∃ x ∈ T, b.contains x := by
  induction bs generalizing S with
  | nil => exact ⟨.done _,by simp [finish],by simp⟩
  | cons b bs ih =>
    let x := GenericPlacement.select S b.centre b.radius
    obtain ⟨inside,fresh⟩ := GenericPlacement.select_spec S b.centre (positive b (.head ..))
    have rest := ih (insert x S) (fun c hc => positive c (.tail _ hc))
      (fun c hc => clear c (.tail _ hc))
    obtain ⟨seq,count,cover⟩ := rest
    refine ⟨.add fresh (clear b (.head ..) x inside) seq,?_,?_⟩
    · change (finish (insert x S) bs).card = _
      rw [count,Finset.card_insert_of_notMem fresh.1,List.length_cons]
      omega
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | later
      · exact ⟨x,includes_initial seq (Finset.mem_insert_self ..),inside⟩
      · exact cover c later

theorem complete {A : Type*} (regions : A → Point → Prop) [∀ i,DecidablePred (regions i)]
    (keep : Center → ℝ → Prop) (S : Finset Point) (bs : List Box)
    (positive : ∀ b ∈ bs, 0<b.radius)
    (clear : ∀ b ∈ bs, ∀ x, b.contains x → ∀ a, ¬regions a x)
    (cover : ∀ o r, EmptyDisk S o r → 4 ≤ (S.filter (fun p => distanceSq p o = r)).card →
      ¬keep o r → ∃ b ∈ bs, ∀ x, b.contains x → distanceSq x o < r) :
    let T := finish S bs
    S ⊆ T ∧ T.card = S.card+bs.length ∧ (∀ a, T.filter (regions a) = S.filter (regions a)) ∧
      ∀ o r, EmptyDisk T o r → 4 ≤ (T.filter (fun p => distanceSq p o = r)).card → keep o r := by
  obtain ⟨steps,count,hit⟩ := in_each_box regions S bs positive clear
  refine ⟨includes_initial steps,count,(preserves regions steps).1,only_protected regions keep steps ?_⟩
  intro o r empty four unwanted
  obtain ⟨b,hb,inside⟩ := cover o r empty four unwanted
  obtain ⟨x,hx,member⟩ := hit b hb
  exact ⟨x,hx,inside x member⟩

theorem site_count {S : Finset Point} {bs : List Box} {M : ℕ}
    (count : (finish S bs).card = S.card+bs.length) (guarded : S.card ≤ 4*M+3)
    (triangle_budget : bs.length+5 ≤ 2*S.card) : (finish S bs).card ≤ 12*M+4 := by omega

end MostLikelyDelaunay.CompletionBoxes
