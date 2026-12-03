-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ForestWalkCore
import MostLikelyDelaunay.Fold

namespace MostLikelyDelaunay.ForestWalk
open WordMachine CompileStructural CompilePair CompileLists GridForest
open ForestWalkCore (edge pair_size action)

def tape (enc : Encoding α) := pack (edge enc)

theorem tape_cons (enc : Encoding α) (e : α×α) (rs : Edges α) :
    tape enc (e::rs)=pairWord (edge enc e) (tape enc rs) := rfl

theorem tape_size (enc : Encoding α) (e : α×α) (rs : Edges α) :
    (tape enc (e::rs)).length=2*(2*(enc e.1).length+1+(enc e.2).length)+1+(tape enc rs).length := by
  rw [tape_cons,pair_size]
  change 2*(pairWord _ _).length+1+_=_
  rw [pair_size]

theorem gain [DecidableEq α] (enc : Encoding α) (xs : Edges α) (x : α) :
    (enc (xs.foldl action x)).length≤(enc x).length+(tape enc xs).length := by
  induction xs generalizing x with
  | nil=>simp [tape,pack]
  | cons e es ih=>
    rw [List.foldl_cons,tape_size]
    have h:=ih (action x e)
    apply h.trans
    change (enc (if x=e.1 then e.2 else x)).length+_≤_
    split <;> omega

def width := FaceCost.P.times (.k 2) .var
def machine := Fold.machine ForestWalkCore.assign width

theorem ordered [DecidableEq α] (enc : Encoding α) (inject : Function.Injective enc) (rs : Edges α) (x : α) :
    (execute machine (pairWord (enc x) (tape enc rs)) []).val=enc (rs.foldl action x) := by
  apply Fold.exact_fold enc (edge enc) action ForestWalkCore.assign width
    (ForestWalkCore.assign_exact enc inject)
  intro pre rest eq
  subst rs
  simp only [Fold.state,pair_size,pack_append,List.length_append,width,FaceCost.P.atN]
  have h:=gain enc pre x
  change _≤_+(pack (edge enc) pre).length at h
  omega

theorem representative_reverse [DecidableEq α] (enc : Encoding α) (inject : Function.Injective enc)
    (rs : Edges α) (x : α) :
    (execute machine (pairWord (enc x) (tape enc rs.reverse)) []).val=enc (representative rs x) := by
  rw [ordered enc inject,ForestWalkCore.reverse_action]

theorem finite_walk {n : ℕ} (enc : Encoding (Fin n)) (inject : Function.Injective enc)
    (rs : Edges (Fin n)) (x : Fin n) :
    (execute machine (pairWord (enc x) (tape enc rs.reverse)) []).val=enc (PlaneEmbeddingKeys.walk x rs).val := by
  rw [(PlaneEmbeddingKeys.walk_spec x rs).1,representative_reverse enc inject]

end MostLikelyDelaunay.ForestWalk
