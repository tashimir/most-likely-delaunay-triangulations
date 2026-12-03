-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellPlaceBound

namespace MostLikelyDelaunay.CellPlace
open WordMachine LayoutCode LayoutLists SiteFractions CellPlaceBound
open CompilePair CompileLists

private def one : Op (Acc×XY) Acc :=
  let p:=(fst.R.pair (snd.pair fst.L)).comp CellSelect.select
  fst.L.pair ((p.pair fst.R).comp cons)

private def step := ForestWalkCore.feed join one.tm

private theorem update (s : Acc) (p : XY) :
    (execute step (enc s) (enc p)).val=enc (next s p) := by
  rw [step,ForestWalkCore.fed,join_ok]
  exact one.run (s,p)

private def initial : Op (Frac×List XY) (Acc×List XY) :=
  (fst.pair (konst [])).pair snd

private def finish : Op Acc (List XY) := snd.comp (rev (α:=XY))

def machine := Fold.thenDo initial.tm
  (Fold.thenDo (Fold.machine step budget) finish.tm)

def points (d : Frac) (xs : List XY) := (xs.foldl next (d,[])).2.reverse

theorem writes (d : Frac) (xs : List XY) :
    (execute machine (enc (d,xs)) []).val=enc (points d xs) := by
  rw [machine,Fold.thenDo,Compose.exact_result,Compose.exact_result,initial.run]
  change (execute _ (execute _ (Fold.state enc enc ((d,[]):Acc) xs) []).val []).val=_
  rw [Fold.exact_fold enc enc next step budget update _ _ (by rintro pre rest rfl;exact room d pre rest)]
  exact finish.run _

def place : Op (Frac×List XY) (List XY) := ⟨fun p=>points p.1 p.2,machine,fun p=>writes p.1 p.2⟩

private theorem visit (xs : List XY) (acc : List XY) (d : Frac) (hd : proper d) (pos : 0<val d)
    (hs : ∀ x∈xs,good x) (ha : ∀ a∈acc,good a) (uniq : (acc.map xy).Nodup) :
    let ys := (xs.foldl next (d,acc)).2
    (∀ a∈ys,good a) ∧ ys.reverse.map xy=(acc.map xy).reverse ++
      GenericPlacement.place (acc.map xy).toFinset (val d) (xs.map xy) := by
  induction xs generalizing acc with
  | nil=>exact ⟨ha,by simp [GenericPlacement.place]⟩
  | cons x xs ih=>
    let p:=CellSelect.select.val (acc,x,d)
    obtain ⟨g,e⟩:=CellSelect.selector acc x d (hs x (by simp)) hd ha uniq
    change good p at g
    change xy p=_ at e
    have newSite:xy p ∉ (acc.map xy).toFinset:=e ▸ (GenericPlacement.select_spec _ _ pos).2.1
    have all:∀ y∈p::acc,good y:=by intro y h;rcases List.mem_cons.mp h with rfl|h;exact g;exact ha y h
    have unique:((p::acc).map xy).Nodup:=List.nodup_cons.mpr ⟨by simpa using newSite,uniq⟩
    obtain ⟨guard,done⟩:=ih (p::acc) (fun a aIn=>hs a (List.mem_cons_of_mem _ aIn)) all unique
    refine ⟨guard,?_⟩
    change ((xs.foldl next (d,p::acc)).2.reverse).map xy=_
    rw [done];simp [e,GenericPlacement.place,List.append_assoc]

theorem exact_placement (xs : List XY) (d : Frac) (hd : proper d) (pos : 0<val d) (hs : ∀ x∈xs,good x) :
    let ys:=place.val (d,xs)
    (∀ y∈ys,good y) ∧ ys.map xy=GenericPlacement.place ∅ (val d) (xs.map xy) := by
  obtain ⟨h,e⟩:=visit xs [] d hd pos hs (by simp) (by simp)
  exact ⟨fun y hy=>h y (List.mem_reverse.mp hy),by simpa [place,points] using e⟩

end MostLikelyDelaunay.CellPlace
