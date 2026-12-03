-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.BinaryOps
import MostLikelyDelaunay.LayoutLists
import MostLikelyDelaunay.DecoderCost

namespace MostLikelyDelaunay.CheckerLongest
open LayoutCode LayoutLists WordMachine BinaryOps
open CompileLists (pack pack_append)
open ForestWalkCore (pair_size)
abbrev Names := List N

def pick (acc item : Names) : Names := if acc.length ≤ item.length then item else acc

def compareLists : Op (Names×Names) Names :=
  choose (((fst.comp length).pair (snd.comp length)).comp le) snd fst

private def step := ForestWalkCore.feed CompilePair.join compareLists.tm

private theorem step_ok (a x : Names) :
    (execute step (enc a) (enc x)).val=enc (pick a x) := by
  rw [step,ForestWalkCore.fed,CompilePair.join_ok]
  refine (compareLists.run (a,x)).trans (congrArg enc ?_)
  change (if decide (a.length ≤ x.length) then x else a)=pick a x
  by_cases h:a.length ≤ x.length <;> simp [h,pick]

private theorem gain (pre : List Names) (a : Names) :
    (enc (pre.foldl pick a)).length ≤ (enc a).length+(pack enc pre).length := by
  induction pre generalizing a with
  | nil => simp [pack]
  | cons y ys ih =>
    rw [List.foldl_cons]
    have c:=ih (pick a y)
    change _ ≤ (enc a).length+(CompilePair.pairWord (enc y) (pack enc ys)).length
    rw [pair_size]
    apply c.trans
    by_cases h:a.length ≤ y.length <;> simp only [pick,h,ite_true,ite_false] <;> omega

private def width := FaceCost.P.times (.k 2) .var

private def fold : Op (Names×List Names) Names where
  val z:=z.2.foldl pick z.1
  tm:=Fold.machine step width
  run z:=by
    obtain ⟨a,xs⟩:=z
    apply Fold.exact_fold enc enc pick step width step_ok a xs
    rintro pre rest rfl
    simp only [Fold.state,pair_size,pack_append,List.length_append,width,FaceCost.P.atN]
    have h:=gain pre a
    omega

def best : Op (List Names) Names := ((konst []).pair rev).comp fold

theorem best_cons (x : Names) (xs : List Names) :
    best.val (x::xs)=pick (best.val xs) x := by
  change (x::xs).reverse.foldl pick []=pick (xs.reverse.foldl pick []) x
  rw [List.reverse_cons,List.foldl_append];rfl

theorem first_maximum (xs : List Names) :
    (best.val xs).map N.n=DecoderCost.largest (xs.map (List.map N.n)) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [best_cons,List.map_cons,DecoderCost.largest,←ih]
    simp only [List.length_map,pick]
    split <;> rfl

end MostLikelyDelaunay.CheckerLongest
