-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GeometryFields
import MostLikelyDelaunay.CellRealizationCost

namespace MostLikelyDelaunay.GeometryFieldCost

open CellRealization GeometryLabels GeometryFields GridCurves FaceCost FaceCost.Code

abbrev Mark := Cell × ℚ
abbrev Row := Point × Point
abbrev Input := List Point × List Mark × ℚ

def fourthOrZero : List Point → Point
  | _::_::_::d::_ => d
  | _ => (0,0)

private def fourthC : Code (List Point) Point where
  val := fourthOrZero
  cost xs := 2*width xs+8
  cap := .plus (.times (.k 3) .var) (.k (width ((0,0):Point)+8))
  valid xs := by
    have le : width (fourthOrZero xs)≤width xs+width ((0,0):Point) := by
      cases xs with | nil => simp [fourthOrZero] | cons x xs => ?_
      cases xs with | nil => simp [fourthOrZero] | cons y xs => ?_
      cases xs with | nil => simp [fourthOrZero] | cons z xs => ?_
      cases xs with
      | nil => simp [fourthOrZero]
      | cons d rest =>
        change width d≤width x+1+(width y+1+(width z+1+(width d+1+width rest)))+_
        omega
    change width _+_≤3*width xs+(width ((0,0):Point)+8)
    omega

def row (c : Cell) (f : ℚ) : Row := (site c 3, f • rayQ c 3)

def rowsC : Code (List Mark) (List Row) :=
  let p : Code Mark Point := compose fourthC (compose CellRealizationCost.fourC fstC)
  let o : Code Mark Point := compose CellRealizationCost.centreC fstC
  let offset := pair (mul sndC (sub (left p) (left o))) (mul sndC (sub (right p) (right o)))
  mapWith idC (compose (pair p offset) sndC)

theorem rows (marks : List Mark) : rowsC.val marks=marks.map (fun m => row m.1 m.2) := by
  apply List.map_congr_left
  intro ⟨c,f⟩ _
  change (fourthOrZero (CellRealizationCost.fourC.val c),_)=_
  have get : fourthOrZero (CellRealizationCost.fourC.val c)=site c 3 := by
    rw [CellRealizationCost.fourC_value];rfl
  change (fourthOrZero (CellRealizationCost.fourC.val c),(f*((fourthOrZero (CellRealizationCost.fourC.val c)).1-(centre c.pos).1),
    f*((fourthOrZero (CellRealizationCost.fourC.val c)).2-(centre c.pos).2)))=_
  rw [get];rfl

private def findOffset : Code (List Row × Point) Point :=
  let target : Code ((List Row × Point) × Row) Point := right fstC
  let key : Code ((List Row × Point) × Row) Point := left sndC
  optionC (findWith fstC (eqQ (sqC target key) (constC 0))) (constC (0,0)) (right sndC)

def lookup (rows : List Row) (p : Point) : Point :=
  ((rows.find? (fun r => decide (p=r.1))).map Prod.snd).getD (0,0)

private theorem sqzero (p q : Point) : VoronoiSegment.sq p q=0 ↔ p=q := by
  constructor
  · intro sign;apply Prod.ext
    · have := sq_nonneg (p.2-q.2); unfold VoronoiSegment.sq at sign
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith only [sign,this,sq_nonneg (p.1-q.1)]))
    · have := sq_nonneg (p.1-q.1); unfold VoronoiSegment.sq at sign
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith only [sign,this,sq_nonneg (p.2-q.2)]))
  · rintro rfl;simp [VoronoiSegment.sq]

theorem found (rs : List Row) (p : Point) : findOffset.val (rs,p)=lookup rs p := by
  unfold findOffset optionC
  dsimp only
  rw [findWith_val]
  simp only [eqQ,compose,compareOp,pair,primitive,constC]
  simp only [sqC_val,right,left,fstC,sndC,compose,sqzero,lookup]
  cases rs.find? (fun r => decide (p=r.1)) <;> rfl

def shiftC : Code ((ℚ × List Row) × Point) Point :=
  let off := compose findOffset (pair (right fstC) sndC)
  let a : Code ((ℚ × List Row) × Point) ℚ := left fstC
  pair (add (left sndC) (mul a (left off))) (add (right sndC) (mul a (right off)))

def code : Code Input (List Point) :=
  compose (mapC shiftC) (pair (pair (right sndC) (compose rowsC (left sndC))) fstC)

theorem evaluated (ps : List Point) (marks : List Mark) (σ : ℚ) :
    code.val (ps,marks,σ)=ps.map (fun p => p+σ • lookup (marks.map (fun m => row m.1 m.2)) p) := by
  change ps.map _=_
  apply List.map_congr_left
  intro p _
  have eq := found (rowsC.val marks) p
  change (p.1+σ*(findOffset.val (rowsC.val marks,p)).1,p.2+σ*(findOffset.val (rowsC.val marks,p)).2)=_
  rw [eq,rows]; rfl

theorem polynomial : ∃ C d : ℕ,∀ data : Input,
    width (code.val data)+code.cost data≤C*(width data+1)^d := by
  obtain ⟨C,d,h⟩:=code.cap.power
  exact ⟨C,d,fun data => (code.valid data).trans (h _)⟩

end MostLikelyDelaunay.GeometryFieldCost
