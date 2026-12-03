-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CutMap
import MostLikelyDelaunay.ForestFromEdges
import MostLikelyDelaunay.PlaneEmbeddingCost

namespace MostLikelyDelaunay.RotationCut
open WordMachine CompileStructural CompileLists CompilePair GridForest
open ForestWalk (tape representative_reverse)
open CompileFirst (binary run_binary)
open Fold (side halves thenDo)
open ForestWalkCore (edge)
open EmptyMachine (fixed fixed_ok)

def env (enc : Encoding α) : Encoding (α × Edges α) :=
  fun t=>pairWord (enc t.1) (tape enc t.2.reverse)

private def atRoot := thenDo (side true) ForestWalk.machine
private def atEnd := thenDo
  (binary (thenDo (side false) (side true)) (thenDo (side true) (side false)) join)
  ForestWalk.machine

private def test := binary atRoot atEnd ForestEquality.machine

def item := CompileSelect.choose test
  (binary (side false) (fixed []) join) (fixed [])

def keep [DecidableEq α] (s : α×Edges α) (e : α×α) : Option (α×α) :=
  if representative s.2 s.1=representative s.2 e.1 then some e else none

theorem item_ok [DecidableEq α] (enc : Encoding α) (inj : Function.Injective enc)
    (s : α×Edges α) (e : α×α) :
    (execute item (pairWord (env enc s) (edge enc e)) []).val=pack (edge enc) (keep s e).toList := by
  let x:=pairWord (env enc s) (edge enc e)
  have root : (execute atRoot x []).val=enc (representative s.2 s.1) := by
    rw [atRoot,thenDo,Compose.exact_result,show (execute (side true) x []).val=env enc s from halves true ..]
    exact representative_reverse enc inj ..
  have endpt : (execute atEnd x []).val=enc (representative s.2 e.1) := by
    simp only [x,env,edge,prod,atEnd,thenDo,Compose.exact_result,run_binary,halves,ite_true,
      Bool.false_eq_true,ite_false,join_ok,representative_reverse enc inj]
  have tested : (execute test x []).val=CompileUnary.flag
      (decide (representative s.2 s.1=representative s.2 e.1)) := by
    rw [test,run_binary,root,endpt,ForestEquality.exact_eq]
    simp only [inj.eq_iff]
  change (execute item x []).val=_
  rw [item,CompileSelect.selected _ _ _ _ _ tested]
  by_cases h:representative s.2 s.1=representative s.2 e.1
  · simp only [h,decide_true,ite_true,run_binary,fixed_ok,join_ok,keep]
    rw [show (execute (side false) x []).val=edge enc e from halves false ..]
    rfl
  · simp [h,keep,fixed_ok,pack]

private def prepare := binary
  (binary (side true) (thenDo (side false) (side true)) join)
  (thenDo (thenDo (side false) (side false)) (side false)) join

def machine := thenDo prepare (CutMap.machine item)

theorem chosen [DecidableEq α] (enc : Encoding α) (inj : Function.Injective enc)
    (v : α) (f : Output α) :
    (execute machine (pairWord (enc v) (ForestSplitStep.output enc f)) []).val=
    tape enc (f.chords.filter (fun e=>decide (representative f.rules v=representative f.rules e.1))) := by
  have prep : (execute prepare (pairWord (enc v) (ForestSplitStep.output enc f)) []).val=
      pairWord (env enc (v,f.rules)) (tape enc f.chords) := by
    simp only [prepare,ForestSplitStep.output,env,run_binary,thenDo,Compose.exact_result,
      halves,ite_true,Bool.false_eq_true,ite_false,join_ok]
  rw [machine,thenDo,Compose.exact_result,prep]
  unfold tape
  rw [CutMap.exact_filterMap (env enc) (edge enc) (edge enc) keep item (item_ok enc inj)]
  apply congrArg (pack (edge enc))
  generalize f.chords=es
  induction es with
  | nil=>rfl
  | cons e es ih=>by_cases h:representative f.rules v=representative f.rules e.1 <;>
      simp [keep,h,ih]

theorem exact_choose {n : ℕ} (v : Fin n) (f : Output (Fin n)) :
    (execute machine (pairWord (ForestFromEdges.vertex v)
      (ForestSplitStep.output ForestFromEdges.vertex f)) []).val=
      tape ForestFromEdges.vertex (PlaneEmbeddingCost.chooseEdges f.rules v f.chords).val := by
  rw [chosen _ (ForestFromEdges.vertex_injective n), (PlaneEmbeddingCost.choice ..).1]
  congr 1

theorem exact_chordList {n : ℕ} (v : Fin n) (es : Edges (Fin n)) :
    (execute machine (pairWord (ForestFromEdges.vertex v)
      (ForestSplitStep.output ForestFromEdges.vertex (splitEdges es))) []).val =
      tape ForestFromEdges.vertex (PlaneEmbeddingInput.chordList es v) := by
  rw [exact_choose, (PlaneEmbeddingCost.choice ..).1]
  apply congrArg (tape ForestFromEdges.vertex)
  apply List.filter_congr
  intro e _
  have h := ((correct es).2.2 v e.1).trans
    ((spanning es ..).symm.trans ((correct (splitEdges es).tree).2.2 v e.1).symm)
  by_cases eq : representative (splitEdges es).rules v = representative (splitEdges es).rules e.1
  · simp [eq, show PlaneEmbeddingForest.key (splitEdges es).tree v =
      PlaneEmbeddingForest.key (splitEdges es).tree e.1 from h.mp eq]
  · simp [eq, show PlaneEmbeddingForest.key (splitEdges es).tree v ≠
      PlaneEmbeddingForest.key (splitEdges es).tree e.1 from fun z => eq (h.mpr z)]

theorem bit_polynomial : ∃ C k : ℕ,∀ w : Word,
    (execute machine w []).val.length+(execute machine w []).cost≤C*(w.length+1)^k := by
  obtain ⟨C,k,h⟩:=WordMachine.cost machine
  exact ⟨C,k,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.RotationCut
