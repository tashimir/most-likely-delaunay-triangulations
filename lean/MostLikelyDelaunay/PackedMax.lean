-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PackedBase
import MostLikelyDelaunay.GraphCompare

namespace MostLikelyDelaunay.PackedMax
open GridEdgeListProducer GridComponentSeparation PackedBase BuildCircuit
open WordMachine CompilePair Fold CompileLists
open CompileUnary (flag)
open EmptyMachine (fixed fixed_ok)

private def xx := input.R.R.L
private def test := on2 input.L xx GraphCompare.machine
private def selectM := CompileSelect.choose test.machine xx.machine input.L.machine
private def step := MapEnv.feed join selectM
def op (m : ℕ) (p : ℕ×Coord) := max m p.2.1

private theorem update (m : ℕ) (p : ℕ×Coord) :
    (execute step m.bits (row p)).val=(op m p).bits := by
  let w:=pairWord m.bits (row p)
  have xv:xx.val w=p.2.1.bits:=by
    simp only [w,xx,Wire.L,Wire.R,val_side,val_input,proj,ite_true,Bool.false_eq_true,ite_false,row,coord]
  have mv:input.L.val w=m.bits:=proj true _ _
  have testV:(execute test.machine w []).val=flag (decide (m≤p.2.1)) :=by
    rw [test.correct,test,val2,mv,xv,GraphCompare.execute_threshold];rfl
  rw [step,MapEnv.feed_ok,join_ok]
  change (execute selectM w []).val=_
  rw [selectM,CompileSelect.selected _ _ _ _ _ testV,xx.correct,input.L.correct,xv,mv]
  by_cases h:m≤p.2.1
  · simp [h,op]
  · simp [h,op,max_eq_left (Nat.le_of_not_ge h)]

private theorem fold (c : Table) (m : ℕ) : c.foldl op m=max m (mx c) := by
  induction c generalizing m with
  | nil=>simp [mx]
  | cons p c ih=>rw [List.foldl_cons,ih,mx_cons,op,Nat.max_assoc]

private def width : FaceCost.P := .times (.k 4) (.plus .var (.k 1))
def machine := thenDo (PrecisionWords.mk (fixed []) input.machine) (Fold.machine step width)

theorem exact_max (c : Table) : (execute machine (table c) []).val=(mx c).bits := by
  have h:=Fold.exact_fold Nat.bits row op step width update 0 c
  rw [machine,thenDo,Compose.exact_result,PrecisionWords.mk_ok,fixed_ok,input.correct,val_input]
  change (execute _ (state Nat.bits row 0 c) []).val=_
  rw [h,fold,Nat.zero_max]
  rintro pre rest rfl
  let z:=(state Nat.bits row 0 (pre++rest)).length+(pre++rest).length
  have l:(state Nat.bits row 0 (pre++rest)).length=1+(table pre).length+(table rest).length := by
    change (pairWord [] (table (pre++rest))).length=_
    rw [table_append,pair_size,List.length_append];simp [Nat.add_assoc]
  rw [fold,Nat.zero_max]
  change (pairWord (mx pre).bits (table rest)).length≤4*(z+1)
  rw [pair_size]
  have t:=mx_le pre
  dsimp only [z];omega

end MostLikelyDelaunay.PackedMax
