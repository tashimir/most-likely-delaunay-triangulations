-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskResidualCorner

namespace MostLikelyDelaunay.GridDiskFan

open GridContourPeeling
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem sector_corner {l r : V} {ns mid : List V} (h : Sector l r ns mid) : consecutive r l ns := by
  obtain ⟨p,s,rfl,eq⟩ := h
  apply next_rotate (l::s) p
  exact Or.inr ⟨mid,by simp [eq]⟩

private theorem adjacent_start (p s : List V) (l r : V) (absent : l∉p) :
    (p++l::r::s).dropWhile (fun x => x != l)=l::r::s := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    have ne : x≠l := fun e => absent (e ▸ List.mem_cons_self)
    simpa [ne] using ih (fun h => absent (.tail _ h))

theorem middle_of_consecutive {l r : V} {xs : List V} (sp : xs.Nodup)
    (next : consecutive l r xs) : middle l r xs = some [] := by
  have cut (before after : List V) (eq : xs++xs=before++l::r::after) (cl : l∉before) :
      middle l r xs=some [] := by
    unfold middle; rw [eq,adjacent_start _ _ _ _ cl]; simp
  rcases next with ⟨p,s,rfl⟩|⟨m,rfl⟩
  · apply cut p (s++(p++l::r::s)) (by simp)
    exact fun h => (List.nodup_append.mp sp).2.2 _ h _ List.mem_cons_self rfl
  · apply cut (r::m) (m++[l]) (by simp)
    have sp' : ((r::m)++[l]).Nodup := sp
    exact fun h => (List.nodup_append.mp sp').2.2 _ h _ List.mem_cons_self rfl

private def attempt (s : Frame V) (ns order : List V) := do
  let mid ← middle s.left s.right order
  if s.left∈ns ∧ s.right∈ns ∧ mid.Nodup ∧
      (∀ w∈mid, w∉s.outline) ∧ (∀ w∈ns, w∈s.left::(mid++[s.right]))
  then some mid else none

theorem candidate_in_order {s : Frame V} {ns mid : List V} (sp : ns.Nodup)
    (clean : ∀ w∈mid, w∉s.outline)
    (sector : Sector s.left s.right ns mid ∨ Sector s.left s.right ns.reverse mid) :
    candidate s ns=some mid := by
  have takeFan (order : List V) (perm : ∀ v, v∈order ↔ v∈ns) (simple : order.Nodup)
      (sc : Sector s.left s.right order mid) : attempt s ns order=some mid := by
    have members (v) := (perm v).symm.trans (sector_members sc v)
    have shape := sector_simple sc simple
    have middleSimple := (List.nodup_append.mp (List.nodup_cons.mp shape).2).1
    have valid := And.intro ((members _).2 List.mem_cons_self)
      (And.intro ((members s.right).2 (by simp)) (And.intro middleSimple (And.intro clean (fun v => (members v).1))))
    unfold attempt; rw [middle_sector simple sc]
    change (if _ then some mid else none)=some mid
    split
    · rfl
    · rename_i bad; exact (bad valid).elim
  change [ns,ns.reverse].findSome? (attempt s ns)=some mid
  rcases sector with f|r
  · simp [takeFan ns (fun _ => Iff.rfl) sp f]
  · have good := takeFan ns.reverse (fun _ => List.mem_reverse) (by simpa using sp) r
    have opposite : consecutive s.left s.right ns := by simpa using next_reverse (sector_corner r)
    have noMiddle := middle_of_consecutive sp opposite
    have branch : attempt s ns ns=none ∨ attempt s ns ns=some mid := by
      unfold attempt; rw [noMiddle]
      change (if _ then some [] else none)=none ∨ (if _ then some [] else none)=some mid
      split
      · rename_i valid
        right; have empty : mid=[] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro w hw
          have mem := (sector_members r w).2 (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
          have cover := valid.2.2.2.2 w (List.mem_reverse.mp mem)
          rcases List.mem_cons.mp cover with l|rr
          · exact clean w hw (by simp [Frame.outline,l])
          · have eq := List.mem_singleton.mp rr
            exact clean w hw (by simp [Frame.outline,eq])
        rw [empty]
      · exact Or.inl rfl
    rcases branch with h|h <;> simp [h,good]

end MostLikelyDelaunay.GridDiskFan
