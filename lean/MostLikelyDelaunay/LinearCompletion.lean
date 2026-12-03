-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.ChargeDirections
import MostLikelyDelaunay.ChargeCount
import MostLikelyDelaunay.GuardedCompletion

namespace MostLikelyDelaunay.LinearCompletion

open GridCurves FaceCatalogue VoronoiSegment

theorem targets (ps cs : List Point) (enough : 2 ≤ ps.toFinset.card) :
    (catalogue ps cs).length+2 ≤ ps.toFinset.card := by
  classical
  let S := ps.toFinset
  let k := ChargeSlice.chooseSlope S
  let D := (catalogue ps cs).toFinset
  let pool := ChargeSlice.middle k S
  let use := fun d => ChargeSlice.middle k (onCircle S d)
  let dir := fun d p => decide (ChargeSeparation.Hits S d p (-k,1))
  have qual (d) (hd : d ∈ D) := (mem_iff ps cs d).mp (List.mem_toFinset.mp hd)
  have inj := ChargeSlice.injective_on S
  have each (d) (hd : d ∈ D) : 2 ≤ (use d).card := by
    have four : 4 ≤ (onCircle S d).card := (qual d hd).2.1
    have count := ChargeSlice.count_middle (k:=k) (V:=onCircle S d) (by omega)
      (inj.mono (Finset.filter_subset _ _))
    change 2 ≤ (ChargeSlice.middle k (onCircle S d)).card
    omega
  have sub (d) (_ : d ∈ D) : use d ⊆ pool := ChargeSlice.middle_mono k (Finset.filter_subset _ _)
  have small := ChargeCount.le_pool pool D use sub each dir (by
    intro d hd e he p hp hq same
    by_cases up : ChargeSeparation.Hits S d p (-k,1)
    · have pos : dir d p = true := decide_eq_true up
      have hpos : decide (ChargeSeparation.Hits S e p (-k,1)) = true := same.symm.trans pos
      exact ChargeSeparation.unique (qual d hd) (qual e he) up (of_decide_eq_true hpos)
    · have neg : dir d p = false := decide_eq_false up
      have hneg : decide (ChargeSeparation.Hits S e p (-k,1)) = false := same.symm.trans neg
      exact ChargeSeparation.unique (qual d hd) (qual e he)
        ((ChargeDirections.hits_either hp).resolve_left up)
        ((ChargeDirections.hits_either hq).resolve_left (of_decide_eq_false hneg)))
  have extreme := ChargeSlice.count_middle (k:=k) (V:=S) enough inj
  have number : D.card = (catalogue ps cs).length := List.toFinset_card_of_nodup (nodup ps cs)
  change D.card ≤ (ChargeSlice.middle k S).card at small
  change (catalogue ps cs).length+2 ≤ S.card
  omega

theorem guard_count (ps cs : List Point) :
    (GuardedCompletion.guarded ps cs).toFinset.card = ps.toFinset.card+3 := by
  let S := ps.toFinset
  let H := GuardTriangle.halfWidth (S ∪ cs.toFinset)
  let g := GuardedCompletion.guards ps cs
  obtain ⟨a,b,c⟩ := GuardInsertion.fresh S (GuardTriangle.halfWidth_pos (S ∪ cs.toFinset)).le
  have eq : (GuardedCompletion.guarded ps cs).toFinset =
      insert g.top (insert g.right (insert g.left S)) := by
    ext x
    simp [GuardedCompletion.guarded,S,g,or_comm,or_left_comm]
  have a₀ : g.left ∉ S := a.1
  have b₀ : g.right ∉ insert g.left S := b.1
  have c₀ : g.top ∉ insert g.right (insert g.left S) := c.1
  rw [eq,Finset.card_insert_of_notMem c₀,Finset.card_insert_of_notMem b₀,Finset.card_insert_of_notMem a₀]

theorem size (ps cs : List Point)
    (sep : ∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v)
    (empty : ∀ c ∈ cs.toFinset, ∀ x ∈ ps.toFinset, 1 ≤ sq x c) :
    (GuardedCompletion.run ps cs).card ≤ 2*ps.toFinset.card+4 := by
  let ys := GuardedCompletion.guarded ps cs
  let g := GuardedCompletion.guards ps cs
  obtain ⟨_,out⟩ := GuardInsertion.cell_guards ps.toFinset cs.toFinset
  have boundary (c) (hc : c∈cs.toFinset) (x) (hx : x∈ys.toFinset) (hit : sq x c ≤ 1) : sq x c = 1 := by
    rcases List.mem_append.mp (List.mem_toFinset.mp hx) with orig | guard
    · exact le_antisymm hit (empty c hc x (List.mem_toFinset.mpr orig))
    · have realHit : ProtectedCells.distanceSq x (realPoint c) ≤ 1 := by
        rw [real_distance]; exact_mod_cast hit
      have noGuard := (out c hc (realPoint x) realHit).2
      have guard' : x = g.left ∨ x = g.right ∨ x = g.top := by simpa using guard
      apply False.elim
      apply noGuard
      rcases guard' with rfl | rfl | rfl <;> simp [g,GuardedCompletion.guards]
  have n0 : ys.toFinset.card = ps.toFinset.card+3 := guard_count ps cs
  have t := targets ys cs (by omega)
  have exactCount := (RationalCompletion.complete ys cs sep boundary).2.1
  change (RationalCompletion.run ys cs).card ≤ _
  omega

theorem four_site_cells (ps cs : List Point)
    (sep : ∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v)
    (empty : ∀ c ∈ cs.toFinset, ∀ x ∈ ps.toFinset, 1 ≤ sq x c)
    (cover : ∀ x∈ps.toFinset, ∃ c∈cs.toFinset, sq x c = 1)
    (four : ∀ c∈cs.toFinset, (ps.toFinset.filter (fun x => sq x c = 1)).card = 4) :
    (GuardedCompletion.run ps cs).card ≤ 8*cs.toFinset.card+4 ∧
    (GuardedCompletion.run ps cs).card ≤ 12*cs.toFinset.card+4 := by
  let S := ps.toFinset
  let C := cs.toFinset
  let F := fun c => S.filter (fun x => sq x c = 1)
  have sub : S ⊆ C.biUnion F := by
    intro x hx
    obtain ⟨c,hc,eq⟩ := cover x hx
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨hx,eq⟩⟩
  have count : S.card ≤ C.card*4 := calc
    S.card ≤ (C.biUnion F).card := Finset.card_le_card sub
    _ ≤ ∑ c ∈ C, (F c).card := Finset.card_biUnion_le
    _ = ∑ _ ∈ C, 4 := Finset.sum_congr rfl four
    _ = C.card*4 := by simp
  have h := size ps cs sep empty
  change (GuardedCompletion.run ps cs).card ≤ 2*S.card+4 at h
  change _ ≤ 8*C.card+4 ∧ _ ≤ 12*C.card+4
  omega

end MostLikelyDelaunay.LinearCompletion
