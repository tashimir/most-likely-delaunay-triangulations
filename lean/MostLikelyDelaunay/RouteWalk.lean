-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BarOutline
import MostLikelyDelaunay.RouteSegments

namespace MostLikelyDelaunay.RouteWalk

open BarOutline RouteGeometry

def Aligned (a b : Grid) := a.1=b.1 ∨ a.2=b.2

def EvenPoint (p : Grid) := p.1%2=0 ∧ p.2%2=0

def segment (a b : Grid) : RouteSegments.Segment :=
  if a.1=b.1 then .vertical a.1 (min a.2 b.2) (max a.2 b.2)
  else .horizontal a.2 (min a.1 b.1) (max a.1 b.1)

def walk (a : Grid) : List Grid → List Grid
  | [] => []
  | b::bs => stroke a b ++ walk b bs

def nodes (a : Grid) : List Grid → List (Grid × Grid)
  | [] => []
  | b::bs => (a,b)::nodes b bs

theorem axis_mem (a b x : ℤ) : x∈axis a b ↔ (a≤x ∧ x<b) ∨ (b<x ∧ x≤a) := by
  unfold axis
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; split <;> omega
  · rintro (h|h)
    · exact ⟨(x-a).toNat,by omega,by split <;> omega⟩
    · exact ⟨(a-x).toNat,by omega,by split <;> omega⟩

theorem axis_unique (a b : ℤ) : (axis a b).Nodup := by
  apply List.Pairwise.map _ _ List.nodup_range
  intro i j ne
  dsimp; split <;> omega

theorem stroke_unique (a b : Grid) : (stroke a b).Nodup := by
  unfold stroke; split
  · exact List.Pairwise.map _ (fun _ _ ne eq => ne (congrArg Prod.snd eq)) (axis_unique _ _)
  · exact List.Pairwise.map _ (fun _ _ ne eq => ne (congrArg Prod.fst eq)) (axis_unique _ _)

theorem vertical (x a b : ℤ) (p : Grid) : p∈stroke (x,a) (x,b) ↔
    p.1=x ∧ ((a≤p.2 ∧ p.2<b) ∨ (b<p.2 ∧ p.2≤a)) := by
  obtain ⟨u,v⟩ := p
  simp [stroke,axis_mem,Prod.ext_iff,eq_comm,and_comm]

theorem horizontal (y a b : ℤ) (p : Grid) : p∈stroke (a,y) (b,y) ↔
    p.2=y ∧ ((a≤p.1 ∧ p.1<b) ∨ (b<p.1 ∧ p.1≤a)) := by
  obtain ⟨u,v⟩ := p
  by_cases h : a=b
  · subst b; simp [stroke,axis_mem]; omega
  · simp [stroke,h,axis_mem,Prod.ext_iff,eq_comm,and_comm]

theorem stroke_not_end {a b : Grid} (h : Aligned a b) : b∉stroke a b := by
  obtain ⟨x,y⟩ := a; obtain ⟨u,v⟩ := b
  rcases h with hx | hy
  · change x=u at hx; subst u; rw [vertical]; omega
  · change y=v at hy; subst v; rw [horizontal]; omega

theorem in_segment {a b p : Grid} (h : Aligned a b) : RouteSegments.lies (segment a b) p ↔
    p∈stroke a b ∨ p=b := by
  obtain ⟨x,y⟩ := a; obtain ⟨u,v⟩ := b; obtain ⟨px,py⟩ := p
  by_cases hx : x=u
  · subst u; rw [vertical]
    simp only [segment,↓reduceIte,RouteSegments.lies,Prod.mk.injEq,min_le_iff,le_max_iff]
    omega
  · have hy : y=v := h.resolve_left hx
    subst v; rw [horizontal]
    simp only [segment,hx,↓reduceIte,RouteSegments.lies,Prod.mk.injEq,min_le_iff,le_max_iff]
    omega

theorem segment_even (a b : Grid) (ea : EvenPoint a) (eb : EvenPoint b) :
    RouteSegments.evenCorners (segment a b) := by
  unfold segment; split
  all_goals simp only [RouteSegments.evenCorners]; unfold EvenPoint at ea eb
  all_goals exact ⟨by omega,by omega,by omega⟩

theorem trace_eq (last a : Grid) (xs : List Grid) :
    trace last (a::xs)=walk a (xs++[last]) := by
  induction xs generalizing a with
  | nil => simp [trace,walk]
  | cons x xs ih => exact congrArg (stroke a x ++ ·) (ih x)

theorem walk_mem (a : Grid) (xs : List Grid) (p : Grid) :
    p∈walk a xs ↔ ∃ xy∈nodes a xs, p∈stroke xy.1 xy.2 := by
  induction xs generalizing a with
  | nil => simp [walk,nodes]
  | cons b bs ih =>
    rw [walk,List.mem_append,ih]
    simp [nodes]

def consecutiveOn (a : Grid) (xs : List Grid) (p q : Grid) :=
  ∃ xy∈nodes a xs, RouteSegments.edge (segment xy.1 xy.2) p q

theorem induced_walk (a : Grid) (xs : List Grid)
    (even : ∀ xy∈nodes a xs, EvenPoint xy.1 ∧ EvenPoint xy.2)
    (align : ∀ xy∈nodes a xs, Aligned xy.1 xy.2)
    {p q : Grid} (hp : p∈walk a xs) (hq : q∈walk a xs) :
    adjacent p q ↔ consecutiveOn a xs p q := by
  obtain ⟨u,hu,pu⟩ := (walk_mem ..).mp hp
  obtain ⟨v,hv,qv⟩ := (walk_mem ..).mp hq
  have eu := segment_even _ _ (even u hu).1 (even u hu).2
  have ev := segment_even _ _ (even v hv).1 (even v hv).2
  constructor
  · intro adj
    rcases RouteSegments.edge_from_endpoints eu ev ((in_segment (align u hu)).mpr (.inl pu))
      ((in_segment (align v hv)).mpr (.inl qv)) adj with h|h
    · exact ⟨u,hu,h⟩
    · exact ⟨v,hv,h⟩
  · rintro ⟨_,_,_,_,h,_⟩; exact h

end MostLikelyDelaunay.RouteWalk
