-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SiteFractions
import MostLikelyDelaunay.LayoutLists
import MostLikelyDelaunay.CellsTranslate

namespace MostLikelyDelaunay.SiteTranslate
open WordMachine LayoutCode LayoutLists BinaryOps SiteFractions

abbrev Row := N × (List XY × List XY)
def read (a : Row) : CellsTranslate.Tagged := ((a.1.n:ℚ),a.2.1.map xy,a.2.2.map xy)
def properRow (a : Row) := (∀ p∈a.2.1,good p) ∧ (∀ p∈a.2.2,good p)

private def delta : Op (N×Row) N :=
  let d := anum (anum fst fst) (konst (N.mk 4))
  mnum native d snd.L

def move : Op (N×XY) XY :=
  let d := (fst.pair (konst (N.mk 0))).pair (konst (N.mk 1))
  (addF native snd.L d).pair snd.R

theorem move_val (d : N) (p : XY) (ok : good p) :
    good (move.val (d,p)) ∧ xy (move.val (d,p))=((xy p).1+d.n,(xy p).2) := by
  let f : Op (N×XY) Frac:= (fst.pair (konst (N.mk 0))).pair (konst (N.mk 1))
  have h : proper (f.val (d,p)) := Nat.one_ne_zero
  have v : val (f.val (d,p))=(d.n:ℚ) := by change ((d.n:ℚ)-0)/1=_;simp
  exact ⟨⟨(add_ok ..).2 ⟨ok.1,h⟩,ok.2⟩,Prod.ext ((add_val native snd.L f (d,p) ok.1 h).trans (congrArg _ v)) rfl⟩

private def xs (s : Bool) : Op Row (List XY) := if s then snd.L else snd.R
def column (s : Bool) : Op (N×List Row) (List XY) :=
  ((delta.pair (snd.comp (xs s))).comp move.mapE).flatE
def both : Op (N×List Row) (List XY×List XY) := (column true).pair (column false)

theorem moved (r : N) (rows : List Row) (s : Bool) (ok : ∀ a∈rows,properRow a) :
    ((column s).val (r,rows)).map xy =
      rows.flatMap fun a => ((xs s).val a).map fun p=>((xy p).1 + (2*(r.n:ℚ)+4)*a.1.n,(xy p).2) := by
  change ((rows.flatMap fun a=>((xs s).val a).map (fun p=>move.val (delta.val (r,a),p)))).map xy=_
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro a ha
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  have h : good p := by cases s <;> first | exact (ok a ha).1 p hp | exact (ok a ha).2 p hp
  have e:((delta.val (r,a)).n:ℚ)=(2*(r.n:ℚ)+4)*a.1.n := by
    change ((↑((r.n+r.n+4)*a.1.n)):ℚ)=_
    push_cast
    ring
  exact (move_val _ p h).2.trans (by rw [e])

theorem agrees (r : N) (rows : List Row) (ok : ∀ a∈rows,properRow a) :
    let out:=both.val (r,rows)
    (out.1.map xy,out.2.map xy)=CellsTranslate.translated.val ((r.n:ℚ),rows.map read) := by
  dsimp only
  apply Prod.ext
  · rw [show (both.val (r,rows)).1=(column true).val (r,rows) from rfl,moved _ _ _ ok]
    change rows.flatMap _=(((rows.map read).map (fun a=>a.2.1.map
      (fun p=>(p.1+(2*(r.n:ℚ)+4)*a.1,p.2)))).flatten)
    simp [read,List.flatMap_def,Function.comp_def,xs,Op.comp,fst,snd]
  · rw [show (both.val (r,rows)).2=(column false).val (r,rows) from rfl,moved _ _ _ ok]
    change rows.flatMap _=(((rows.map read).map (fun a=>a.2.2.map
      (fun p=>(p.1+(2*(r.n:ℚ)+4)*a.1,p.2)))).flatten)
    simp [read,List.flatMap_def,Function.comp_def,xs,Op.comp,snd]

theorem both_good (r : N) (rows : List Row) (ok : ∀ a∈rows,properRow a) :
    (∀ p∈(both.val (r,rows)).1,good p) ∧ (∀ p∈(both.val (r,rows)).2,good p) := by
  have every (s : Bool) : ∀ p∈(column s).val (r,rows),good p := by
    intro p hp
    change p∈(rows.flatMap fun a=>((xs s).val a).map (fun q=>move.val (delta.val (r,a),q))) at hp
    obtain ⟨a,ha,hp'⟩:=List.mem_flatMap.mp hp
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp'
    have h:good q:=by cases s <;> first | exact (ok a ha).1 q hq | exact (ok a ha).2 q hq
    exact (move_val _ q h).1
  exact ⟨every true,every false⟩

end MostLikelyDelaunay.SiteTranslate
