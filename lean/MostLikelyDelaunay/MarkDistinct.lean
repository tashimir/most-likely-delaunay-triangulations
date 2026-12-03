-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CellSelect
import MostLikelyDelaunay.MarkKeys

namespace MostLikelyDelaunay.MarkDistinct
open LayoutCode LayoutLists LayoutIndex LayoutFrameTools SiteFractions CellFresh

private def key : MarkKeys.Key XY GridCurves.Point where
  fallback:=(whole 0 0,whole 0 0)
  value:=xy
  valid:=good
  cmp:=same
  law:=same_iff

def distinct := MarkKeys.distinct key

theorem read (xs : List XY) (ok : ∀ x∈xs,good x) :
    (distinct.val xs).map xy=(xs.map xy).dedup := MarkKeys.read key xs ok

theorem proper_out (xs : List XY) (ok : ∀ x∈xs,good x) :
    ∀ x∈distinct.val xs,good x := MarkKeys.proper_out key xs ok

theorem length_le (xs : List XY) : (distinct.val xs).length ≤ xs.length := MarkKeys.length_le key xs

def select : Op CellSelect.Input XY := ((fst.comp distinct).pair snd).comp CellSelect.select

theorem selector (xs : List XY) (p : XY) (r : Frac) (hp:good p) (hr:proper r) (hs:∀ x∈xs,good x) :
    good (select.val (xs,p,r)) ∧ xy (select.val (xs,p,r))=
      GenericPlacement.select (xs.map xy).toFinset (xy p) (val r) := by
  have h:=CellSelect.selector (distinct.val xs) p r hp hr (proper_out xs hs)
    (by rw [read xs hs];exact List.nodup_dedup _)
  change good (CellSelect.select.val (distinct.val xs,p,r)) ∧ xy (CellSelect.select.val (distinct.val xs,p,r))=_
  simpa only [read xs hs,List.toFinset_dedup] using h

end MostLikelyDelaunay.MarkDistinct
