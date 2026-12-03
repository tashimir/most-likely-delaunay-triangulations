-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridContourPeeling

namespace MostLikelyDelaunay.GridDiskFan

open GridContourPeeling

variable {V : Type} [DecidableEq V]

def Sector (l r : V) (ns mid : List V) :=
  ∃ before after, ns=before++l::after ∧ after++before=mid++[r]

private theorem drop_to (xs tail : List V) (u : V) (h : u∉xs) :
    (xs++u::tail).dropWhile (fun x => x != u) = u::tail := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x≠u := fun eq => h (by simp [eq])
    have ht : u∉xs := fun e => h (.tail _ e)
    simpa [hx] using ih ht

private theorem take_to (xs tail : List V) (u : V) (h : u∉xs) :
    (xs++u::tail).takeWhile (fun x => x != u) = xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x≠u := fun eq => h (by simp [eq])
    have ht : u∉xs := fun e => h (.tail _ e)
    simp [hx,ih ht]

theorem middle_sector {l r : V} {ns mid : List V} (simple : ns.Nodup)
    (sector : Sector l r ns mid) : middle l r ns=some mid := by
  obtain ⟨b,a,rfl,fan⟩ := sector
  have sp := List.nodup_append.mp simple
  have lb : l∉b := fun h => sp.2.2 _ h _ List.mem_cons_self rfl
  have cap : (a++b).Nodup := by
    obtain ⟨_,sa⟩ := List.nodup_cons.mp sp.2.1
    exact List.nodup_append.mpr ⟨sa,sp.1,fun x hx y hy eq => sp.2.2 _ hy _ (.tail _ hx) eq.symm⟩
  rw [fan] at cap
  have rm : r∉mid := fun hr => (List.nodup_append.mp cap).2.2 _ hr _ List.mem_cons_self rfl
  have rep : (b++l::a)++(b++l::a) = b++l::(mid++r::l::a) := by
    rw [List.append_assoc,List.cons_append,← List.append_assoc a]
    rw [fan]; simp
  unfold middle
  rw [rep,drop_to _ _ _ lb]
  simp [take_to mid (l::a) r rm]

omit [DecidableEq V] in
theorem sector_members {l r : V} {ns mid : List V} (sector : Sector l r ns mid) (v : V) :
    v∈ns ↔ v∈l::(mid++[r]) := by
  obtain ⟨b,a,rfl,fan⟩ := sector
  rw [←fan]; simp only [List.mem_append,List.mem_cons]
  tauto

private def test (s : Frame V) (ns order : List V) := do
  let mid ← middle s.left s.right order
  if s.left∈ns ∧ s.right∈ns ∧ mid.Nodup ∧
      (∀ w∈mid, w∉s.outline) ∧ (∀ w∈ns, w∈s.left::(mid++[s.right]))
  then some mid else none

theorem candidate_sector {s : Frame V} {ns mid : List V}
    (simple : ns.Nodup) (clean : mid.Nodup) (fresh : ∀ u∈mid,u∉s.outline)
    (sector : Sector s.left s.right ns mid ∨ Sector s.left s.right ns.reverse mid) :
    ∃ out, candidate s ns=some out := by
  have check (order : List V) (perm : ∀ v, v∈order ↔ v∈ns) (sp : order.Nodup)
      (sc : Sector s.left s.right order mid) : test s ns order=some mid := by
    have all (v) := (perm v).symm.trans (sector_members sc v)
    have L := (all s.left).2 List.mem_cons_self
    have R := (all s.right).2 (by simp)
    have ok := And.intro L (And.intro R (And.intro clean (And.intro fresh (fun v => (all v).1))))
    unfold test; rw [middle_sector sp sc]
    change (if _ then some mid else none)=some mid
    split
    · rfl
    · rename_i bad; exact (bad ok).elim
  change ∃ out, [ns,ns.reverse].findSome? (test s ns) = some out
  rcases sector with S|S
  · exact ⟨mid,by simp [check ns (fun _ => Iff.rfl) simple S]⟩
  · have rev := check ns.reverse (fun _ => List.mem_reverse) (by simpa using simple) S
    cases first : test s ns ns with
    | some v => exact ⟨v,by simp [first]⟩
    | none => exact ⟨mid,by simp [first,rev]⟩

omit [DecidableEq V] in
theorem frame_present (start before after : List V) (l v r : V) :
    (⟨start++before,l,v,r,after⟩ : Frame V)∈framesFrom start (before++l::v::r::after) := by
  induction before generalizing start with
  | nil => simp [framesFrom]
  | cons x xs ih =>
    cases xs with
    | nil => simp [framesFrom]
    | cons y ys =>
      cases ys with
      | nil => simp [framesFrom]
      | cons z zs =>
        apply List.mem_cons_of_mem
        simpa only [List.append_eq,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using ih (start++[x])

end MostLikelyDelaunay.GridDiskFan
