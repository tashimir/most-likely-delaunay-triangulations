-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RouteInduced

namespace MostLikelyDelaunay.RouteOrder

open BarOutline RouteWalk RouteBoundary RouteInduced RouteGeometry

def move (a b p : Grid) : Grid :=
  if a.1=b.1 then (p.1, if a.2≤b.2 then p.2+1 else p.2-1)
  else (if a.1≤b.1 then p.1+1 else p.1-1,p.2)

def source (rev : Bool) (xy : Grid×Grid) := if rev then xy.2 else xy.1
def target (rev : Bool) (xy : Grid×Grid) := if rev then xy.1 else xy.2

def pieces (rev : Bool) (ss : List (Grid×Grid)) : List Grid :=
  ss.flatMap (fun xy => stroke (source rev xy) (target rev xy))

def step (rev : Bool) (ss : List (Grid×Grid)) (p q : Grid) :=
  ∃ xy∈ss, p∈stroke (source rev xy) (target rev xy) ∧ q=move (source rev xy) (target rev xy) p

abbrev forward (a : Grid) (xs : List Grid) (p q : Grid) := step false (nodes a xs) p q
abbrev backward (a : Grid) (xs : List Grid) (p q : Grid) := step true (nodes a xs) p q

theorem covers {rev ss p q} (h : step rev ss p q) : p∈pieces rev ss := by
  obtain ⟨xy,hs,hp,_⟩ := h
  exact List.mem_flatMap.mpr ⟨xy,hs,hp⟩

theorem functional {rev : Bool} {ss : List (Grid×Grid)} (nd : (pieces rev ss).Nodup)
    {p q r : Grid} (hq : step rev ss p q) (hr : step rev ss p r) : q=r := by
  induction ss with
  | nil => obtain ⟨_,hn,_⟩ := hq; cases hn
  | cons x xs ih =>
    obtain ⟨_,nt,disj⟩ := List.nodup_append.mp nd
    obtain ⟨e,he,pe,qe⟩ := hq
    obtain ⟨f,hf,pf,rf⟩ := hr
    rcases List.mem_cons.mp he with rfl|hte <;> rcases List.mem_cons.mp hf with rfl|htf
    · exact qe.trans rf.symm
    · exact False.elim (disj p pe p (List.mem_flatMap.mpr ⟨_,htf,pf⟩) rfl)
    · exact False.elim (disj p pf p (List.mem_flatMap.mpr ⟨_,hte,pe⟩) rfl)
    · exact ih nt ⟨e,hte,pe,qe⟩ ⟨f,htf,pf,rf⟩

theorem walk_pieces (a : Grid) (xs : List Grid) : pieces false (nodes a xs)=walk a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact congrArg (stroke a x ++ ·) (ih x)

theorem swap_count {a b : Grid} (align : Aligned a b) (p : Grid) :
    (a::stroke b a).count p=(b::stroke a b).count p := by
  have reverse_align : Aligned b a := align.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)
  apply List.perm_iff_count.mp _ p
  apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨stroke_not_end reverse_align,stroke_unique ..⟩)
    (List.nodup_cons.mpr ⟨stroke_not_end align,stroke_unique ..⟩)).mpr
  intro q
  obtain ⟨x,y⟩ := a; obtain ⟨u,v⟩ := b; obtain ⟨i,j⟩ := q
  rcases align with h|h
  · change x=u at h; subst u
    simp only [List.mem_cons,Prod.mk.injEq,vertical]; omega
  · change y=v at h; subst v
    simp only [List.mem_cons,Prod.mk.injEq,horizontal]; omega

def finish (a : Grid) : List Grid → Grid
  | [] => a
  | b::bs => finish b bs

theorem finish_append (a : Grid) (xs ys : List Grid) : finish a (xs++ys)=finish (finish a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih x

theorem closed (b : BarOutline.Bar) : finish (start b) (targets b) = start b := by
  simp [targets,finish_append,finish]

theorem path_count {a xs} (ax : path Aligned a xs) (p : Grid) :
    (a::pieces true (nodes a xs)).count p=((finish a xs)::walk a xs).count p := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have local_count := swap_count ax.1 p
    have tail := ih ax.2
    simp only [List.count_cons] at local_count tail
    simp only [nodes,pieces,List.flatMap_cons,source,target,↓reduceIte,finish,walk,List.count_cons,
      List.count_append]
    change _ + (pieces true (nodes b bs)).count p + _ = _
    omega

theorem unique_pieces {b : BarOutline.Bar} (h : WellFormed b) (rev : Bool) :
    (pieces rev (nodes (start b) (targets b))).Nodup := by
  have nd := simple h
  rw [as_walk] at nd
  cases rev
  · rwa [walk_pieces]
  · rw [List.nodup_iff_count] at *
    intro p
    have pc := path_count (aligned b) p
    rw [closed] at pc
    simp only [List.count_cons] at pc
    have := nd p
    omega

end MostLikelyDelaunay.RouteOrder
