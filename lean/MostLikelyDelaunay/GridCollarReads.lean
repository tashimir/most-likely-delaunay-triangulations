-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRecoveredLabels

namespace MostLikelyDelaunay.GridCollarReads

open GridEdgeListProducer GridRecoveredFaceIndex

def corner (n : ℕ) (rs : Rotation) (d : Arc) := n+(arcRows rs).idxOf d
def hub (n : ℕ) (rs : Rotation) (d : Arc) := n+(arcRows rs).length+faceIndex rs d
def row (n : ℕ) (rs : Rotation) (seed : Arc) := (collar n rs seed).2.1

theorem old_row {n u : ℕ} (rs : Rotation) (seed : Arc) (hu : u<n) :
    row n rs seed u=((rs.lookup u).getD []).flatMap (fun w =>
      [w,corner n rs (w,u),corner n rs (next rs (w,u))]) := by
  simp [row,collar,hu,corner,next]

theorem corner_row (n : ℕ) (rs : Rotation) (seed p : Arc) (member : p∈arcRows rs) :
    row n rs seed (corner n rs p)=
      [p.1,corner n rs (prev rs p),hub n rs p,corner n rs (next rs p),p.2] := by
  let ds := arcRows rs
  have lt : ds.idxOf p<ds.length := List.idxOf_lt_length_of_mem member
  have eq : ds[ds.idxOf p]?=some p := by
    rw [List.getElem?_eq_getElem lt,List.getElem_idxOf]
  change (if n+ds.idxOf p<n then _ else if n+ds.idxOf p<n+ds.length then _ else _)=_
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  have read : (arcRows rs)[corner n rs p-n]?.getD seed=p := by
    change ds[n+ds.idxOf p-n]?.getD seed=p
    rw [Nat.add_sub_cancel_left,eq];rfl
  rw [read]
  rfl

theorem hub_row (n : ℕ) (rs : Rotation) (seed p q : Arc)
    (member : q∈arcRows rs) (eq : faceIndex rs p=(arcRows rs).idxOf q) :
    row n rs seed (hub n rs p)=
      (tour (prev rs) q (arcRows rs).length q).map (corner n rs) := by
  let ds := arcRows rs
  have read : ds[faceIndex rs p]?=some q := by
    rw [eq,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem member),List.getElem_idxOf]
  change (if n+ds.length+faceIndex rs p<n then _ else
    if n+ds.length+faceIndex rs p<n+ds.length then _ else _)=_
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have index : (arcRows rs)[hub n rs p-(n+(arcRows rs).length)]?.getD seed=q := by
    change ds[n+ds.length+faceIndex rs p-(n+ds.length)]?.getD seed=q
    rw [Nat.add_sub_cancel_left,read];rfl
  rw [index]
  rfl

end MostLikelyDelaunay.GridCollarReads
