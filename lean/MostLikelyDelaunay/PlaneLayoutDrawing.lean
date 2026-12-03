-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutSegments
import MostLikelyDelaunay.ContactLayoutFromDrawing

namespace MostLikelyDelaunay.PlaneLayoutDrawing

open OrthogonalVisibility RoutingInput DrawingToCells ContactLayoutFromDrawing PlaneLayoutSegments

structure Drawing (n m : ℕ) where
  row : Fin n → ℕ
  coord : Fin n → ℚ
  lo : Fin m → Fin n
  hi : Fin m → Fin n
  up : ∀ e, row (lo e)<row (hi e)

def slope (P : Drawing n m) (e : Fin m) :=
  (P.coord (P.hi e)-P.coord (P.lo e))/((P.row (P.hi e):ℚ)-P.row (P.lo e))

def tracks (P : Drawing n m) : Tracks (Fin m) where
  low e := P.row (P.lo e)
  high e := P.row (P.hi e)
  slope := slope P
  intercept e := P.coord (P.lo e) - (P.row (P.lo e):ℚ)*slope P e
  rises := P.up

theorem at_lower (P : Drawing n m) (e : Fin m) :
    x (tracks P) e (P.row (P.lo e)) = P.coord (P.lo e) := by simp [x,tracks]

theorem at_upper (P : Drawing n m) (e : Fin m) :
    x (tracks P) e (P.row (P.hi e)) = P.coord (P.hi e) := by
  have d : (P.row (P.hi e):ℚ) - P.row (P.lo e) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (P.up e).ne')
  dsimp [x,tracks,slope]; field_simp; ring

def incident (P : Drawing n m) (e : Fin m) (v : Fin n) := P.lo e=v ∨ P.hi e=v
instance (P : Drawing n m) (e : Fin m) (v : Fin n) : Decidable (incident P e v) := by unfold incident; infer_instance

theorem meet (P : Drawing n m) {e : Fin m} {v : Fin n} (inc : incident P e v) :
    active (tracks P) e (P.row v) ∧ x (tracks P) e (P.row v)=P.coord v := by
  have h : (P.row (P.lo e):ℚ)≤P.row (P.hi e) := by exact_mod_cast (P.up e).le
  rcases inc with rfl|rfl
  · exact ⟨⟨le_rfl,h⟩,at_lower ..⟩
  · exact ⟨⟨h,le_rfl⟩,at_upper ..⟩

def index (P : Drawing n m) (e : Fin m) : ℕ :=
  (PlaneLayoutOrder.layout (tracks P).high (before (tracks P)) (List.finRange m)).idxOf e

theorem index_lt (P : Drawing n m) (ok : Noncrossing (tracks P)) {e f : Fin m} {r : ℕ}
    (ae : active (tracks P) e r) (af : active (tracks P) f r) (lt : x (tracks P) e r<x (tracks P) f r) :
    index P e < index P f :=
  PlaneLayoutOrder.rank_lt _ _ (elimination (tracks P) ok) (before_asym _)
    _ (List.mem_finRange _) (List.mem_finRange _) (compare_at _ ok ae af (.inl lt))

def cols (P : Drawing n m) (v : Fin n) : Finset ℕ :=
  (Finset.univ.filter (fun e => incident P e v)).image (index P)

theorem mem_cols (P : Drawing n m) {v : Fin n} {j : ℕ} :
    j∈cols P v ↔ ∃ e,incident P e v ∧ index P e=j := by simp [cols]

def first (P : Drawing n m) (v : Fin n) :=
  if h : (cols P v).Nonempty then (cols P v).min' h else 0
def last (P : Drawing n m) (v : Fin n) :=
  if h : (cols P v).Nonempty then (cols P v).max' h else 0

theorem extremal (P : Drawing n m) {v : Fin n} (hit : ∃ e, incident P e v) :
    first P v∈cols P v ∧ last P v∈cols P v ∧
    ∀ j∈cols P v,first P v≤j ∧ j≤last P v := by
  obtain ⟨e,inc⟩ := hit
  have full : (cols P v).Nonempty := ⟨_,(mem_cols P).mpr ⟨e,inc,rfl⟩⟩
  simp only [first,last,dite_eq_left full]
  exact ⟨Finset.min'_mem _ _,Finset.max'_mem _ _,fun j hj => ⟨Finset.min'_le _ _ hj,Finset.le_max' _ _ hj⟩⟩

def bars (P : Drawing n m) : Bars n m :=
  ⟨fun v => (first P v:ℚ),fun v => (last P v:ℚ),fun v => (P.row v:ℚ),fun e => (index P e:ℚ),P.lo,P.hi⟩

theorem clear (P : Drawing n m) (rows : Function.Injective P.row)
    (ok : Noncrossing (tracks P)) (touch : ∀ v, ∃ e,incident P e v) : Clear (bars P) := by
  have hits {e : Fin m} {v : Fin n} (inc : incident P e v) :
      (bars P).left v≤(bars P).column e ∧ (bars P).column e≤(bars P).right v := by
    have h := (extremal P (touch v)).2.2 _ ((mem_cols P).mpr ⟨e,inc,rfl⟩)
    change (first P v:ℚ) ≤ index P e ∧ (index P e:ℚ)≤last P v
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  constructor
  · intro v
    have p := extremal P (touch v)
    change (first P v:ℚ)≤last P v
    exact_mod_cast (p.2.2 _ p.2.1).1
  · intro e; change (P.row (P.lo e):ℚ)<P.row (P.hi e); exact_mod_cast P.up e
  · intro e; exact hits (Or.inl rfl)
  · intro e; exact hits (Or.inr rfl)
  · intro e v neL neH lo hi
    change v≠P.lo e at neL; change v≠P.hi e at neH
    have alive : active (tracks P) e (P.row v) := ⟨lo,hi⟩
    have diff : x (tracks P) e (P.row v)≠P.coord v := by
      intro equal
      obtain ⟨f,inc⟩ := touch v
      obtain ⟨af,xf⟩ := meet P inc
      have ne : e≠f := by
        intro eq; subst f; rcases inc with h|h
        · exact neL h.symm
        · exact neH h.symm
      obtain one := (ok e f ne (P.row v) alive af (equal.trans xf.symm)).1
      rcases one with h|h
      · apply neL; apply rows; exact_mod_cast h
      · apply neH; apply rows; exact_mod_cast h
    obtain ⟨minMem,maxMem,all⟩ := extremal P (touch v)
    rcases diff.lt_or_gt with left|right
    · obtain ⟨f,inc,eq⟩ := (mem_cols P).mp minMem
      have ⟨af,xf⟩ := meet P inc
      have less := index_lt P ok alive af (left.trans_eq xf.symm)
      right; change (index P e:ℚ)<first P v; rw [←eq]; exact_mod_cast less
    · obtain ⟨f,inc,eq⟩ := (mem_cols P).mp maxMem
      have ⟨af,xf⟩ := meet P inc
      have less := index_lt P ok af alive (xf.trans_lt right)
      left; change (last P v:ℚ) < index P e; rw [←eq]; exact_mod_cast less

def edges (P : Drawing n m) : Edges n m := fun e => (P.lo e,P.hi e)

theorem has_incident (P : Drawing n m) (H : Cubic (edges P)) (v : Fin n) : ∃ e, incident P e v := by
  by_contra! no
  have a : ∀ e, P.lo e≠v := fun e eq => no e (.inl eq)
  have b : ∀ e, P.hi e≠v := fun e eq => no e (.inr eq)
  have h := H v
  simp [VisibilityOutline.ends,edges,a,b] at h

theorem completed (P : Drawing n m) (rows : Function.Injective P.row)
    (ok : Noncrossing (tracks P)) (cubic : Cubic (edges P))
    {t u : ℚ} (ht : 0<t ∧ t<1/4) (hu : 0<u ∧ u<1/4) :
    let r := runDrawing (bars P) t u
    CompletionInput r.val.1 r.val.2 ∧ CompletionTheorem.Specification r.val.1 r.val.2 ∧
      r.val.2.length≤96643*(n+1)^3 := by
  obtain ⟨_,_,main⟩ := from_drawing
  have rep : Represents (bars P) (edges P) := fun _ => .inl ⟨rfl,rfl⟩
  obtain ⟨a,b,c,_⟩ := main (edges P) (bars P) rep cubic (clear P rows ok (has_incident P cubic)) ht hu
  exact ⟨a,b,c⟩

end MostLikelyDelaunay.PlaneLayoutDrawing
