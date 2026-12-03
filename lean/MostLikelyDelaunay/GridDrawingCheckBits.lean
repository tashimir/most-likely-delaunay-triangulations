-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDrawingCheck

namespace MostLikelyDelaunay.GridDrawingCheckBits

open GridCurves GridDrawingCheck PlaneLayoutGrid PlaneLayoutGridTables FaceCost FaceCost.Code
open PlaneLayoutTables (boolOr)

variable {α : Type} [Width α]

private theorem or_val (a b : Code α Bool) (x : α) :
    (boolOr a b).val x=true ↔ a.val x=true ∨ b.val x=true := by
  change (if a.val x then true else b.val x)=true ↔ _
  cases a.val x <;> simp

private theorem and_val (a b : Code α Bool) (x : α) :
    (boolAnd a b).val x=true ↔ a.val x=true ∧ b.val x=true := by
  exact Iff.of_eq (Bool.and_eq_true _ _)

private theorem lt_val (a b : Code α ℚ) (x : α) : (ltQ a b).val x=true ↔ a.val x < b.val x :=
  decide_eq_true_iff

private theorem le_val (a b : Code α ℚ) (x : α) : (leQ a b).val x=true ↔ a.val x ≤ b.val x :=
  decide_eq_true_iff

def strict (a b : Code α ℚ) : Code α Bool :=
  boolOr (boolAnd (ltQ (constC 0) a) (ltQ (constC 0) b)) (boolAnd (ltQ a (constC 0)) (ltQ b (constC 0)))

def weak (a b : Code α ℚ) : Code α Bool :=
  let z := constC (0:ℚ)
  boolOr (boolAnd (leQ z a) (boolAnd (leQ z b) (boolOr (ltQ z a) (ltQ z b))))
    (boolAnd (leQ a z) (boolAnd (leQ b z) (boolOr (ltQ a z) (ltQ b z))))

def ordered (a b c d : Code α ℚ) : Code α Bool :=
  boolAnd (leQ a c) (boolAnd (leQ a d) (boolAnd (leQ b c) (leQ b d)))

def gap (a b c d : Code α ℚ) : Code α Bool :=
  let diff (u v : Code α ℚ) := boolOr (ltQ u v) (ltQ v u)
  boolAnd (diff a b) (boolAnd (diff c d) (boolOr (ordered a b c d) (ordered c d a b)))

private theorem gap_val (a b c d : Code α ℚ) (x : α) :
    (gap a b c d).val x = true ↔ axisGap (a.val x) (b.val x) (c.val x) (d.val x) := by
  simp only [gap,ordered,or_val,and_val,lt_val,le_val,← ne_iff_lt_or_gt,axisGap]

def good (a b c d : Code α Point) : Code α Bool :=
  let p := orientC a b c
  let q := orientC a b d
  let u := orientC c d a
  let v := orientC c d b
  boolOr (strict p q) (boolOr (strict u v) (boolOr (boolAnd (weak p q) (weak u v))
    (boolOr (gap (left a) (left b) (left c) (left d)) (gap (right a) (right b) (right c) (right d)))))

theorem good_val (a b c d : Code α Point) (x : α) :
    (good a b c d).val x=true ↔ Good (a.val x) (b.val x) (c.val x) (d.val x) := by
  simp only [good,strict,weak,or_val,and_val,lt_val,le_val,gap_val]
  rfl

abbrev Segment := ℚ × (Point × Point)

def segment : Code (Input × Entry) Segment :=
  let coords (label : Code (Input × Entry) ℚ) := right (compose findV (pair label (left fstC)))
  pair (left sndC) (pair (coords (left (right sndC))) (coords (right (right sndC))))

theorem segment_val (P : GridInput n m) (e : Fin m) :
    segment.val (input P,edge P e) = ((e.val:ℚ),pt P (P.g e).1,pt P (P.g e).2) := by
  change ((e.val:ℚ),(findV.val (((P.g e).1.val:ℚ), (input P).1)).2,(findV.val (((P.g e).2.val:ℚ), (input P).1)).2)=_
  rw [find_vertex P (P.g e).1,find_vertex P (P.g e).2]
  rfl

def pairTest : Code (Segment × Segment) Bool :=
  boolOr (eqQ (left fstC) (left sndC))
    (good (left (right fstC)) (right (right fstC)) (left (right sndC)) (right (right sndC)))

def program : Code Input Bool :=
  let rows := mapWith sndC segment
  compose allC (mapWith (allPairs rows rows) (compose pairTest sndC))

theorem accepted {n m} (P : GridInput n m) (yes : program.val (input P)=true) :
    meetsOnlyAtEnds P := by
  apply certifies
  apply List.all_eq_true.mpr
  intro e _
  apply List.all_eq_true.mpr
  intro f _
  apply decide_eq_true
  let rows := mapWith (sndC : Code Input (List Entry)) segment
  let row (i : Fin m) : Segment := ((i.val:ℚ),pt P (P.g i).1,pt P (P.g i).2)
  have mem (i : Fin m) : row i ∈ rows.val (input P) :=
    List.mem_map.mpr ⟨edge P i,List.mem_ofFn.mpr ⟨i,rfl⟩,segment_val P i⟩
  change (((rows.val (input P)).product (rows.val (input P))).map pairTest.val).all id=true at yes
  have h : pairTest.val (row e,row f)=true := List.all_eq_true.mp yes _
    (List.mem_map.mpr ⟨(row e,row f),List.mem_product.mpr ⟨mem e,mem f⟩,rfl⟩)
  rcases (or_val _ _ _).mp h with eq|ok
  · left
    apply Fin.ext
    change decide ((e.val:ℚ)=f.val)=true at eq
    exact_mod_cast of_decide_eq_true eq
  · exact Or.inr ((good_val ..).mp ok)

theorem polynomial : ∃ C k : ℕ, ∀ x : Input, program.cost x ≤ C*(width x+1)^k := by
  obtain ⟨c,k,h⟩ := program.cap.power
  exact ⟨c,k,fun x => (Nat.le_add_left _ _).trans ((program.valid x).trans (h _))⟩

end MostLikelyDelaunay.GridDrawingCheckBits
