-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarLinks
import MostLikelyDelaunay.GridDiskCharts

namespace MostLikelyDelaunay.GridCollarBoundary
open GridDiskStars GridDiskFan

variable {V : Type} [DecidableEq V]

theorem interior {faces : Finset (Finset V)} {u : V} {ns : List V} {out : Finset V}
    (off : u∉out) (chart : Interior (triangles faces) u ns) :
    Interior (triangles (faces.erase out)) u ns := by
  obtain ⟨v,vs,rfl,old⟩ := chart
  refine ⟨v,vs,rfl,fun a b => ?_⟩
  have ne : ({u,a,b}:Finset V)≠out := fun eq => off (eq ▸ (by simp))
  simpa only [triangles,Finset.mem_erase,ne_eq,ne,not_false_eq_true,true_and] using old a b

omit [DecidableEq V] in
private theorem close (x : V) (xs : List V) (r l a b : V) :
    path x (xs++[r,l]) a b ↔ path x (xs++[r]) a b ∨ side r l a b := by
  induction xs generalizing x with
  | nil => simp [path]
  | cons y ys ih => simp only [List.cons_append,path,ih]; tauto

omit [DecidableEq V] in
private theorem no_shortcut {l r y : V} {ys : List V}
    (nd : (l::y::(ys++[r])).Nodup) {a b : V} (p : path l (y::(ys++[r])) a b) :
    ¬ side r l a b := by
  obtain ⟨hl,tail⟩ := List.nodup_cons.mp nd
  have yr : y≠r := by
    intro h
    exact (List.nodup_cons.mp tail).1 (by simp [h])
  rcases p with f|g
  · simp only [side] at f ⊢
    have lr : l≠r := fun e => hl (by simp [e])
    grind
  · obtain ⟨ha,hb⟩ := endpoints g
    rintro (⟨_,rfl⟩|⟨rfl,_⟩)
    · exact hl hb
    · exact hl ha

theorem exterior {faces : Finset (Finset V)} {u l r x : V} {xs ns : List V}
    (ul : u≠l) (ur : u≠r)
    (nd : (l::x::(xs++[r])).Nodup)
    (order : Sector l r ns (x::xs) ∨ Sector l r ns.reverse (x::xs))
    (old : Link (triangles faces) u (ring l (x::(xs++[r])))) :
    Exterior (triangles (faces.erase {u,l,r})) u ns l r := by
  refine ⟨x::xs,order,fun a b => ?_⟩
  have ends : ring l (x::(xs++[r])) a b ↔
      path l (x::(xs++[r])) a b ∨ side r l a b := by
    simpa [ring,List.append_assoc] using close l (x::xs) r l a b
  change ({u,a,b}:Finset V)∈faces.erase {u,l,r} ↔ path l (x::(xs++[r])) a b
  rw [Finset.mem_erase]
  constructor
  · rintro ⟨neq,mem⟩
    rcases ends.1 ((old _ _).1 mem) with h|h
    · exact h
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (neq (by rw [Finset.pair_comm])).elim
      · exact (neq rfl).elim
  · intro h
    refine ⟨?_,(old _ _).2 (ends.2 (.inl h))⟩
    intro eq
    have hl := (Finset.ext_iff.mp eq l).2 (by simp)
    have hr := (Finset.ext_iff.mp eq r).2 (by simp)
    have lr : l≠r := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl hr
    apply no_shortcut nd h
    unfold side
    grind

end MostLikelyDelaunay.GridCollarBoundary
