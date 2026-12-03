-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellRealizationCanonical
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

namespace MostLikelyDelaunay.CellRealization

open RouteGeometry OrthogonalVisibility
open VisibilityOutline (outline)
open BarOutline (boundary)

abbrev RealPoint := LatticePacking.Point

def midpointR (a b : Grid) : RealPoint := ((a.1:ℝ)+b.1,(a.2:ℝ)+b.2)

def onCircle (a : Grid) (x : RealPoint) : Prop := LatticePacking.sqdist x (LatticePacking.centre a)=1

def closedDisk (a : Grid) (x : RealPoint) : Prop := LatticePacking.sqdist x (LatticePacking.centre a)≤1

private theorem real_sep {a b : Grid} (h : a≠b) :
    4≤LatticePacking.sqdist (LatticePacking.centre a) (LatticePacking.centre b) := by
  have u := separated h
  simp only [VoronoiSegment.sq,centre] at u
  simp only [LatticePacking.sqdist,LatticePacking.centre]
  exact_mod_cast u

private theorem lattice_step {a b : Grid} (ne : a≠b)
    (d : LatticePacking.sqdist (LatticePacking.centre a) (LatticePacking.centre b)=4) :
    adjacent a b := by
  let p : GridCurves.Point := (((centre a).1+(centre b).1)/2, ((centre a).2+(centre b).2)/2)
  have dist : VoronoiSegment.sq (centre a) (centre b)=4 := by
    simp only [LatticePacking.sqdist,LatticePacking.centre] at d
    simp only [VoronoiSegment.sq,centre]
    exact_mod_cast d
  have qa : 4*VoronoiSegment.sq p (centre a)=VoronoiSegment.sq (centre a) (centre b) := by
    simp only [p,VoronoiSegment.sq]; ring
  have qb : 4*VoronoiSegment.sq p (centre b)=VoronoiSegment.sq (centre a) (centre b) := by
    simp only [p,VoronoiSegment.sq]; ring
  obtain ⟨k,h,_,_⟩ := contact ne (x:=p) (by linarith only [qb,dist]) (by linarith only [qa,dist])
  rw [h]; exact next_adjacent _ _

theorem real_contact {a b : Grid} (ne : a≠b) {x : RealPoint} (ha : closedDisk a x) (hb : closedDisk b x) :
    adjacent a b ∧ x=midpointR a b ∧ onCircle a x ∧ onCircle b x := by
  let A := LatticePacking.centre a
  let B := LatticePacking.centre b
  have sum : 2*LatticePacking.sqdist x A+2*LatticePacking.sqdist x B=
      LatticePacking.sqdist A B+(2*x.1-A.1-B.1)^2+(2*x.2-A.2-B.2)^2 := by
    unfold LatticePacking.sqdist; ring
  have sep : 4≤LatticePacking.sqdist A B := real_sep ne
  have ia : LatticePacking.sqdist x A≤1 := ha
  have ib : LatticePacking.sqdist x B≤1 := hb
  have x0 := sq_nonneg (2*x.1-A.1-B.1)
  have y0 := sq_nonneg (2*x.2-A.2-B.2)
  have d : LatticePacking.sqdist A B=4 := by linarith
  have xx : 2*x.1-A.1-B.1=0 := sq_eq_zero_iff.mp (by linarith)
  have yy : 2*x.2-A.2-B.2=0 := sq_eq_zero_iff.mp (by linarith)
  refine ⟨lattice_step ne d,?_,show LatticePacking.sqdist x A=1 by linarith,
    show LatticePacking.sqdist x B=1 by linarith⟩
  apply Prod.ext <;> simp only [A,B,LatticePacking.centre,midpointR] at xx yy ⊢ <;> linarith

theorem midpoint_on {a b : Grid} (h : adjacent a b) :
    onCircle a (midpointR a b) ∧ onCircle b (midpointR a b) := by
  have k := next_direction h
  generalize hh : CycleRecords.direction a b=dir at k
  rw [←k]
  cases dir <;> dsimp [onCircle,midpointR,LatticePacking.sqdist,LatticePacking.centre,next] <;>
    push_cast <;> constructor <;> ring

theorem real_tangent_iff {a b : Grid} (ne : a≠b) :
    (∃! x : RealPoint, onCircle a x ∧ onCircle b x) ↔ adjacent a b := by
  constructor
  · rintro ⟨x,⟨h₁,h₂⟩,_⟩
    exact (real_contact ne h₁.le h₂.le).1
  · intro h
    exact ⟨_,midpoint_on h,fun x hx => (real_contact ne hx.1.le hx.2.le).2.1⟩

theorem disjoint_interiors {a b : Grid} (ne : a≠b) (x : RealPoint) :
    ¬(LatticePacking.sqdist x (LatticePacking.centre a)<1 ∧ LatticePacking.sqdist x (LatticePacking.centre b)<1) := by
  rintro ⟨ha,hb⟩
  exact (ne_of_lt ha) (real_contact ne ha.le hb.le).2.2.1

theorem no_triple_disk {a b c : Grid} (ab : a≠b) (ac : a≠c) (bc : b≠c) (x : RealPoint) :
    ¬(closedDisk a x ∧ closedDisk b x ∧ closedDisk c x) := by
  rintro ⟨ha,hb,hc⟩
  have widen (z : Grid) (hin : closedDisk z x) : LatticePacking.reaches x z :=
    le_trans hin (by norm_num)
  have card := LatticePacking.at_most_two id Function.injective_id x ({a,b,c} : Finset Grid) (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> first | exact widen _ ha | exact widen _ hb | exact widen _ hc)
  simp [ab,ac,bc] at card

theorem bridges_injective {n m} (D : Bars n m) : Function.Injective (fun e => bridge (corridor D e)) := by
  intro e f eq
  by_contra diff
  have same := congrArg Prod.fst eq
  change (column D e:ℤ)=(column D f:ℤ) at same
  have gap := column_gap D diff
  omega

theorem centres_nodup {n m} (D : Bars n m) (ok : Clear D) : (VisibilityOutline.centres D).Nodup := by
  let bs := (List.ofFn (outline D)).flatMap boundary
  have single : bs.Nodup := by
    unfold bs
    rw [List.ofFn_eq_map,List.flatMap_map,List.nodup_flatMap]
    constructor
    · exact fun i _ => RouteRanked.nodup D ok i
    · have nd := List.nodup_finRange n
      apply nd.imp
      intro i j ne p hp hq
      exact vertex_separation (chart D ok) (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,rfl⟩)
        (fun eq => ne (layout_levels D eq)) (OrthogonalSolid.boundary_solid D ok i hp)
        (OrthogonalSolid.boundary_solid D ok j hq) (close_refl p)
  refine List.nodup_append.mpr ⟨single,List.nodup_ofFn_ofInjective (bridges_injective D),?_⟩
  intro p hp q hq eq
  obtain ⟨_,hb,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hq
  exact bridge_off_solid (chart D ok) (List.mem_ofFn.mpr ⟨e,rfl⟩) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    (eq ▸ OrthogonalSolid.boundary_solid D ok i hp)

theorem real_centres_nodup {n m} (D : Bars n m) (ok : Clear D) :
    ((VisibilityOutline.centres D).map LatticePacking.centre).Nodup := by
  apply (centres_nodup D ok).map
  intro a b h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  simp only [LatticePacking.centre] at x y
  apply Prod.ext
  · exact_mod_cast (show (a.1:ℝ)=b.1 by linarith)
  · exact_mod_cast (show (a.2:ℝ)=b.2 by linarith)

theorem at_most_one_bridge {n m} (D : Bars n m) (ok : Clear D) (p : Grid) {i j : Fin m}
    (hi : adjacent p (bridge (corridor D i))) (hj : adjacent p (bridge (corridor D j))) : i=j := by
  have eq := unique_near_bridge (chart D ok) (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,rfl⟩) hi hj
  exact bridges_injective D (congrArg bridge eq)

theorem cycle_tangencies {n m} (D : Bars n m) (ok : Clear D) {i j : Fin n}
    {w : CycleRecords.Window} {q : Grid} (hw : w∈CycleRecords.windows (boundary (outline D i)))
    (hq : q∈boundary (outline D j)) (ne : w.1.2≠q) :
    (∃! x : RealPoint, onCircle w.1.2 x ∧ onCircle q x) ↔ i=j ∧ (q=w.1.1 ∨ q=w.2) := by
  rw [real_tangent_iff ne]
  have mid : w.1.2∈boundary (outline D i) := by
    rw [←CycleRecords.middle (boundary (outline D i))]; exact List.mem_map.mpr ⟨w,hw,rfl⟩
  constructor
  · intro adj
    have same : i=j := by
      by_contra neq
      exact vertex_separation (chart D ok) (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,rfl⟩)
        (fun eq => neq (layout_levels D eq)) (OrthogonalSolid.boundary_solid D ok i mid)
        (OrthogonalSolid.boundary_solid D ok j hq) (adjacent_close adj)
    subst j
    obtain ⟨a,b,h⟩ := OrthogonalOrder.designated_turn D ok i
    have sz : 3≤(boundary (outline D i)).length := by rw [h]; simp only [List.length_append,List.length_cons]; omega
    have cases := (window_directions (OutlineValidity.actual_sides D ok i) (RouteRanked.even D i) sz hw).2
    have step := next_direction adj
    have ⟨pre,post⟩ := window_adjacent hw
    refine ⟨rfl,?_⟩
    rcases cases (CycleRecords.direction w.1.2 q) (by rwa [step]) with dir|dir
    · exact Or.inr (step.symm.trans ((congrArg (next w.1.2) dir).trans (next_direction post)))
    · exact Or.inl (step.symm.trans ((congrArg (next w.1.2) dir).trans (next_direction pre)))
  · rintro ⟨_,rfl|rfl⟩
    · exact (window_adjacent hw).1
    · exact (window_adjacent hw).2

theorem bridge_tangencies {n m} (D : Bars n m) (ok : Clear D) (e : Fin m) (i : Fin n) {p : Grid}
    (hp : p∈boundary (outline D i)) :
    (∃! x : RealPoint, onCircle (bridge (corridor D e)) x ∧ onCircle p x) ↔
      ∃ s : Side, i=OrthogonalOrder.atVertex D e s ∧ p=tip (corridor D e) s := by
  have own := OrthogonalSolid.boundary_solid D ok i hp
  have E : corridor D e ∈List.ofFn (corridor D) := List.mem_ofFn.mpr ⟨e,rfl⟩
  have I : bar D i∈List.ofFn (bar D) := List.mem_ofFn.mpr ⟨i,rfl⟩
  have ne : bridge (corridor D e)≠p := fun h => bridge_off_solid (chart D ok) E I (h ▸ own)
  rw [real_tangent_iff ne]
  have owner_eq (s : Side) : owner (corridor D e) s=(bar D (OrthogonalOrder.atVertex D e s)).level := by
    cases s <;> rfl
  constructor
  · intro adj
    obtain ⟨s,h,hit⟩ := (bridge_neighbours (chart D ok) E I).mp ⟨own,adj⟩
    exact ⟨s,layout_levels D (h.symm.trans (owner_eq s)),hit⟩
  · rintro ⟨s,rfl,hit⟩
    exact ((bridge_neighbours (chart D ok) E I).mpr ⟨s,owner_eq s,hit⟩).2

theorem bridge_diameter (e : Corridor) :
    let x := LatticePacking.centre (bridge e)
    midpointR (bridge e) (tip e .lower)=(x.1,x.2-1) ∧
    midpointR (bridge e) (tip e .upper)=(x.1,x.2+1) := by
  dsimp [LatticePacking.centre,bridge,midpointR,tip]
  push_cast
  constructor <;> apply Prod.ext <;> dsimp <;> ring

theorem bridges_do_not_touch {n m} (D : Bars n m) (ok : Clear D) {e f : Fin m} (h : e≠f) :
    ¬ ∃ x : RealPoint, closedDisk (bridge (corridor D e)) x ∧ closedDisk (bridge (corridor D f)) x := by
  rintro ⟨x,he,hf⟩
  have ne : bridge (corridor D e)≠bridge (corridor D f) := fun eq => h (bridges_injective D eq)
  exact bridges_apart (chart D ok) (List.mem_ofFn.mpr ⟨e,rfl⟩) (List.mem_ofFn.mpr ⟨f,rfl⟩)
    (fun eq => ne (congrArg bridge eq)) (adjacent_close (real_contact ne he hf).1)

end MostLikelyDelaunay.CellRealization
