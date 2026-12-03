-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskDualSides
import MostLikelyDelaunay.GridDiskWalkColours

namespace MostLikelyDelaunay.GridDiskStars

open GridDiskFan GridDiskWalkColours
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem prev_extend (pre : List V) (x l : V) : (x::pre).reverse.headD l=pre.reverse.headD x := by
  cases eq : pre.reverse <;> simp [List.reverse_cons,eq]

omit [DecidableEq V] in
private theorem through_fan {E F : Type} (sides : E→F×F) (edge : V→E) (face : V→V→F)
    (l : V) (mid : List V) (r : V)
    (step : ∀ pre x post, mid=pre++x::post →
      let a := face (pre.reverse.headD l) x
      let b := face x (post.headD r)
      sides (edge x)=(a,b) ∨ sides (edge x)=(b,a)) :
    Flanks sides (face l (mid.headD r)) (mid.map edge) (face (mid.reverse.headD l) r) := by
  induction mid generalizing l with
  | nil => rfl
  | cons x xs ih =>
    have first := step [] x xs rfl
    have rest := ih x (fun pre y post eq => by
      have all := step (x::pre) y post (show x::xs=(x::pre)++y::post by rw [eq]; rfl)
      simpa only [prev_extend] using all)
    exact ⟨face x (xs.headD r),first,by simpa only [prev_extend] using rest⟩

theorem middle_flanks {F : Finset (Finset V)} {u l r : V} {mid : List V}
    (triple : ∀ f∈F,f.card=3) (nodup : (l::(mid++[r])).Nodup)
    (loop : ∀ v∈l::(mid++[r]),u≠v)
    (inside : ∀ x∈mid,∀ w,triangles F u x w ↔ path l (mid++[r]) x w) :
    Flanks (edgeSides F) (some (triangleID u l (mid.headD r))) (mid.map (fun x => {u,x}))
      (some (triangleID u (mid.reverse.headD l) r)) := by
  apply through_fan _ (fun x => ({u,x}:Finset V)) (fun a b => some (triangleID u a b)) l mid r
  intro pre x post eq
  let a := pre.reverse.headD l
  let b := post.headD r
  have simpleFan := nodup
  rw [eq] at simpleFan
  obtain ⟨ab,other⟩ := opposite_internal simpleFan
  have leftMem : a∈l::pre := by simpa [a] using Cut.head_in pre.reverse l
  have fresh : u≠a := loop a (by rw [eq]; simp only [List.mem_cons,List.mem_append] at leftMem ⊢; tauto)
  have ux : u≠x := loop x (by simp [eq])
  have ax : a≠x := by
    have p := (Cut.subpaths _ _ _ _ _ simpleFan).1
    have p' : ((l::pre)++[x]).Nodup := p
    exact (List.nodup_append.mp p').2.2 _ leftMem _ List.mem_cons_self
  have edge := two_faces ux triple fresh.symm ax ab (fun w => (inside x (by simp [eq]) w).trans (eq ▸ other w))
  simpa only [triangleID_swap u x a,a,b] using edge

theorem chart_flanks {F : Finset (Finset V)} {u l r : V} {ns : List V}
    (triple : ∀ f∈F,f.card=3) (noLoop : u∉ns) (simple : ns.Nodup)
    (chart : Exterior (triangles F) u ns l r) :
    ∃ mid, (Sector l r ns mid ∨ Sector l r ns.reverse mid) ∧
      let start := some (triangleID u l (mid.headD r))
      let finish := some (triangleID u (mid.reverse.headD l) r)
      (edgeSides F {u,l}=(none,start) ∨ edgeSides F {u,l}=(start,none)) ∧
      (edgeSides F {u,r}=(none,finish) ∨ edgeSides F {u,r}=(finish,none)) ∧
      Flanks (edgeSides F) start (mid.map (fun x => {u,x})) finish := by
  obtain ⟨mid,ordered,chart⟩ := chart
  have nodup := ordered.elim (fun h => sector_simple h simple)
    (fun h => sector_simple h (by simpa using simple))
  have all (v : V) : v∈l::(mid++[r]) → v∈ns := by
    rcases ordered with f|b
    · exact (sector_members f _).2
    · exact fun e => List.mem_reverse.mp ((sector_members b _).2 e)
  have loop : ∀ v∈l::(mid++[r]), u≠v := fun _ hv eq => noLoop (eq ▸ all _ hv)
  refine ⟨mid,ordered,?_,?_,?_⟩
  · exact one_face (loop _ List.mem_cons_self) triple (fun w => (chart _ _).trans (from_start nodup w))
  · have endFace := one_face (loop r (by simp)) triple (fun w => (chart _ _).trans (from_end nodup w))
    simpa only [triangleID_swap u r (mid.reverse.headD l)] using endFace
  · exact middle_flanks triple nodup loop (fun x _ w => chart x w)

end MostLikelyDelaunay.GridDiskStars
