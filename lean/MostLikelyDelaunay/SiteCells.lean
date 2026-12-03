-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SiteLocal

namespace MostLikelyDelaunay.SiteCells
open WordMachine LayoutCode LayoutLists BinaryOps
open SiteFractions SiteLocal CellRealization
open Marks (Tagged ZGrid)
open GeometryLabels (site)
open GeometryFields (rayQ)

abbrev Data := Ratio × Tagged
def cell (a : Data) := Marks.interpret (ratio a.1) a.2
def valid (a : Data) := a.1.2.n ≠ 0

variable {α : Type} [Rep α]

def centreCode (p : Op α ZGrid) : Op α XY :=
  let twice (z : Op α Signed) :=
    ((anum z.L z.L).pair (anum z.R z.R)).pair (konst (N.mk 1))
  (twice p.L).pair (twice p.R)

theorem centre_correct (p : Op α ZGrid) (a : α) :
    good ((centreCode p).val a) ∧ xy ((centreCode p).val a)=centre (Marks.point (p.val a)) := by
  constructor
  · exact ⟨Nat.one_ne_zero,Nat.one_ne_zero⟩
  · apply Prod.ext <;> simp [xy,centreCode,anum,Op.pair,Op.comp,fst,snd,plus,konst,val,
      Marks.point,Marks.integer,centre] <;> ring

def shiftXY (M : Arithmetic) (p q : Op α XY) := (addF M p.L q.L).pair (addF M p.R q.R)

theorem shift_value (M : Arithmetic) (p q : Op α XY) (a : α) (hp : good (p.val a)) (hq : good (q.val a)) :
    good ((shiftXY M p q).val a) ∧ xy ((shiftXY M p q).val a)=shift (xy (p.val a)) (xy (q.val a)) := by
  change (proper ((addF M p.L q.L).val a) ∧ proper ((addF M p.R q.R).val a)) ∧ _
  exact ⟨⟨(add_ok ..).2 ⟨hp.1,hq.1⟩,(add_ok ..).2 ⟨hp.2,hq.2⟩⟩,
    Prod.ext (add_val M p.L q.L a hp.1 hq.1) (add_val M p.R q.R a hp.2 hq.2)⟩

def base : Op Data XY := centreCode snd.L
def radial (M : Arithmetic) : Op Data XY := rotateXY snd.R.L (signedRay M snd.R.R fst)
def lastSite (M : Arithmetic) := shiftXY M base (radial M)

def cardinal (f : Shape→Dir) : Op Data XY :=
  rotateXY snd.R.L (byShape snd.R.R fun s=>konst (normed (f s)))

theorem cardinal_correct (f : Shape→Dir) (a : Data) :
    good ((cardinal f).val a) ∧ xy ((cardinal f).val a)=rotate (cell a).dir (unit (f (cell a).shape)) := by
  let p : Op Data XY:=byShape snd.R.R fun s=>konst (normed (f s))
  have e : p.val a=normed (f (cell a).shape) := shape_val ..
  have h:=unit_ok (f (cell a).shape)
  obtain ⟨ok,he⟩:=rotation (snd.R.L : Op Data Dir) p a (e ▸ h.1)
  exact ⟨ok,he.trans (by rw [e,h.2]; rfl)⟩

theorem radial_correct (M : Arithmetic) (a : Data) (ok : valid a) :
    good ((radial M).val a) ∧ xy ((radial M).val a)=rotate (cell a).dir (fourth (cell a).shape (cell a).t) := by
  let p : Op Data XY := signedRay M snd.R.R fst
  have h:=ray_val M (snd.R.R : Op Data Shape) fst a ok
  obtain ⟨g,e⟩:=rotation (snd.R.L : Op Data Dir) p a h.1
  exact ⟨g,e.trans (congrArg (rotate (cell a).dir) h.2)⟩

def firstThree (M : Arithmetic) (f : Shape→Dir) := shiftXY M base (cardinal f)

theorem three_correct (M : Arithmetic) (f : Shape→Dir) (a : Data) :
    good ((firstThree M f).val a) ∧ xy ((firstThree M f).val a)=place (cell a) (unit (f (cell a).shape)) := by
  have hc:=centre_correct (snd.L : Op Data ZGrid) a
  have hr:=cardinal_correct f a
  obtain ⟨g,e⟩:=shift_value M base (cardinal f) a hc.1 hr.1
  exact ⟨g,e.trans (congrArg₂ shift hc.2 hr.2)⟩

theorem last_correct (M : Arithmetic) (a : Data) (ok : valid a) :
    good ((lastSite M).val a) ∧ xy ((lastSite M).val a)=site (cell a) 3 := by
  have hc:=centre_correct (snd.L : Op Data ZGrid) a
  have hr:=radial_correct M a ok
  obtain ⟨g,e⟩:=shift_value M base (radial M) a hc.1 hr.1
  exact ⟨g,e.trans (congrArg₂ shift hc.2 hr.2)⟩

private def prepend (x : Op α XY) (xs : Op α (List XY)) := (x.pair xs).comp cons
def verticesCode (M : Arithmetic) : Op Data (List XY) :=
  prepend (firstThree M fun _=>.east) (prepend (firstThree M entry) (prepend
    (firstThree M side) (prepend (lastSite M) (konst []))))

theorem four (M : Arithmetic) (a : Data) (ok : valid a) :
    ((verticesCode M).val a).map xy=vertices (cell a) ∧ ∀ p∈(verticesCode M).val a,good p := by
  obtain ⟨oa,ha⟩:=three_correct M (fun _=>.east) a
  obtain ⟨ob,hb⟩:=three_correct M entry a
  obtain ⟨oc,hc⟩:=three_correct M side a
  obtain ⟨od,hd⟩:=last_correct M a ok
  constructor
  · change [xy ((firstThree M (fun _=>.east)).val a),xy ((firstThree M entry).val a),
      xy ((firstThree M side).val a),xy ((lastSite M).val a)]=[_,_,_,_]
    rw [ha,hb,hc,hd]; rfl
  · intro p h
    change p∈[_,_,_,_] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption

def allCells : Op (List Data) (List (List XY)) := OpMap (verticesCode native)

theorem physical (cs : List Data) (h : ∀ c∈cs,valid c) :
    ∃ rows : List (List XY), (execute allCells.tm (enc cs) []).val=enc rows ∧
      rows.map (List.map xy)=cs.map (fun a=>vertices (cell a)) ∧ ∀ r∈rows,∀ p∈r,good p := by
  refine ⟨cs.map (verticesCode native).val,allCells.run cs,?_,?_⟩
  · rw [List.map_map]; exact List.map_congr_left fun c hc=>(four native c (h c hc)).1
  · intro r hr
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hr
    exact (four native c (h c hc)).2

end MostLikelyDelaunay.SiteCells
