-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputBoundary
import MostLikelyDelaunay.GridRealizerCanonical

namespace MostLikelyDelaunay.BitGridInputRestore

open GridInsertion

variable {V : Type} [DecidableEq V]

structure Contour (s : State V) (xs : List V) : Prop where
  listed : ∀ u, s.front u ↔ u ∈ xs
  ordered : xs.Pairwise fun u w => s.x u < s.x w

theorem base_contour {a b : V} (h : a≠b) : Contour (State.init a b) [a,b] := by
  refine ⟨fun u => by simp [State.init],?_⟩
  simp [State.init,h]

theorem restore {s : State V} (good : s.Good) {z l r : V} (fresh : ¬s.seen z)
    (pre mid suf : List V) (outline : Contour s ((pre++[l])++(mid++(r::suf)))) :
    let step : Step V := ⟨z,l,r⟩
    s.Proper step ∧ Contour (s.grow step) ((pre++[l])++(z::r::suf)) ∧
    ∀ w ∈ l::(mid++[r]), (s.grow step).edge z w ∧ (s.grow step).edge w z := by
  let a := pre++[l]
  let b := r::suf
  have ls : l ∈ a := by simp [a]
  have rs : r ∈ b := by simp [b]
  have allFront {u} (h : u ∈ a++(mid++b)) := (outline.listed _).2 h
  have frontA {u} (h : u∈a) : s.front u := allFront (List.mem_append_left _ h)
  have frontB {u} (h : u∈b) : s.front u := allFront (by simp [h])
  have frontM {u} (h : u∈mid) : s.front u := allFront (by simp [h])
  have nz {u} (h : s.front u) : u≠z := fun e => fresh (e ▸ good.contour.inside _ h)
  have splitA := List.pairwise_append.mp outline.ordered
  have splitM := List.pairwise_append.mp splitA.2.1
  have ordA : a.Pairwise (fun u w => s.x u<s.x w) := splitA.1
  have ordB : b.Pairwise (fun u w => s.x u<s.x w) := splitM.2.1
  have lower {u} (h : u∈a) : s.x u≤s.x l := by
    rcases List.mem_append.mp h with hh|hh
    · exact ((List.pairwise_append.mp splitA.1).2.2 _ hh _ (by simp)).le
    · simpa only [List.mem_singleton.mp hh] using (le_refl (s.x l))
  have upper {u} (h : u∈b) : s.x r≤s.x u := by
    rcases List.mem_cons.mp h with rfl|hh
    · rfl
    · exact ((List.pairwise_cons.mp ordB).1 _ hh).le
  have bridge {u w} (hu : u∈a) (hw : w∈b) : s.x u<s.x w :=
    splitA.2.2 _ hu _ (List.mem_append_right _ hw)
  have inside {u} (h : u∈mid) : s.x l<s.x u ∧ s.x u<s.x r :=
    ⟨splitA.2.2 _ ls _ (List.mem_append_left _ h),splitM.2.2 _ h _ rs⟩
  let step : Step V := ⟨z,l,r⟩
  change s.Proper step ∧ Contour (s.grow step) (a++(z::b)) ∧ _
  refine ⟨⟨fresh,frontA ls,frontB rs,bridge ls rs⟩,⟨?_,?_⟩,?_⟩
  · intro u
    change (u=z ∨ (s.front u ∧ (s.x u≤s.x l ∨ s.x r≤s.x u))) ↔ u∈a++z::b
    constructor
    · rintro (rfl|⟨fu,hu⟩)
      · simp
      · have mem := (outline.listed _).1 fu
        change u ∈ a++(mid++b) at mem
        rcases List.mem_append.mp mem with ha|hmb
        · exact List.mem_append_left _ ha
        · rcases List.mem_append.mp hmb with hm|hb
          · obtain ⟨lx,xr⟩ := inside hm
            omega
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
    · intro mem
      rcases List.mem_append.mp mem with ha|hb
      · exact Or.inr ⟨frontA ha,Or.inl (lower ha)⟩
      · rcases List.mem_cons.mp hb with rfl|hb
        · exact Or.inl rfl
        · exact Or.inr ⟨frontB hb,Or.inr (upper hb)⟩
  · apply List.pairwise_append.mpr
    refine ⟨ordA.imp_of_mem (fun h1 h2 h => old_lt s.x (nz (frontA h1)) (nz (frontA h2)) h),?_,?_⟩
    · apply List.pairwise_cons.mpr
      exact ⟨fun _ h => above s.x (nz (frontB h)) (bridge ls h),
        ordB.imp_of_mem (fun h1 h2 h => old_lt s.x (nz (frontB h1)) (nz (frontB h2)) h)⟩
    · intro u hu w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact below s.x (nz (frontA hu)) (lower hu)
      · exact old_lt s.x (nz (frontA hu)) (nz (frontB hw)) (bridge hu hw)
  · intro w hw
    have nb : s.neighbor step w := by
      rcases List.mem_cons.mp hw with rfl|hm
      · exact ⟨frontA ls,le_rfl,(bridge ls rs).le⟩
      · rcases List.mem_append.mp hm with hm|hr
        · exact ⟨frontM hm,(inside hm).1.le,(inside hm).2.le⟩
        · have e := List.mem_singleton.mp hr
          subst w
          exact ⟨frontB rs,(bridge ls rs).le,le_rfl⟩
    exact ⟨Or.inr (Or.inl ⟨rfl,nb⟩),Or.inr (Or.inr ⟨rfl,nb⟩)⟩

end MostLikelyDelaunay.BitGridInputRestore
