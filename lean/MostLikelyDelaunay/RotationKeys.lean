-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RotationSemantics
import MostLikelyDelaunay.CutMap
import MostLikelyDelaunay.PathScan
import MostLikelyDelaunay.FrontDictionary

namespace MostLikelyDelaunay.RotationKeys
open RotationModel RotationSemantics WordMachine PlaneEmbeddingForest
open ForestFromEdges (vertex vertex_injective)
open Fold PrecisionWords CompilePair CompileLists
open CompileUnary (flag)
open PathScan (peek shift head_ok tail_ok)
open EmptyMachine (fixed fixed_ok)
open TMRegisterScan (bank)
open BuildCircuit (input)

private def item := CompileSelect.choose (thenDo (side false) (GraphScan.machine peek))
  (recWord (thenDo (side false) (GraphScan.machine shift))) (fixed [])

private theorem item_ok (t : Event n) :
    (execute item (pairWord [] (token t)) []).val=pack vertex (label t).toList := by
  have test : (execute (thenDo (side false) (GraphScan.machine peek)) (pairWord [] (token t)) []).val=
      flag ((token t).headD false) := by rw [thenDo,Compose.exact_result,halves,head_ok];rfl
  rw [item,CompileSelect.selected _ _ _ _ _ test]
  cases t with
  | inl d=>exact fixed_ok ..
  | inr v=>
    change (execute (recWord _) (pairWord [] (token (.inr v))) []).val=_
    rw [rec_ok,thenDo,Compose.exact_result,halves,tail_ok]
    simp [label,pack,token,VertexContour.node]

private def nodesM := thenDo (mk (fixed []) input.machine) (CutMap.machine item)
private theorem nodes_ok (xs : List (Event n)) :
    (execute nodesM (pack token xs) []).val=pack vertex (xs.filterMap label) := by
  rw [nodesM,thenDo,Compose.exact_result,mk_ok,fixed_ok,input.correct,BuildCircuit.val_input]
  exact CutMap.exact_filterMap (fun (_:Unit)=>[]) token vertex (fun _=>label)
    item (fun _ t=>item_ok t) () xs

private theorem dedup_names (xs : List (Fin n)) :
    (execute FrontDictionary.machine (pack vertex xs) []).val=pack vertex xs.dedup := by
  have eq (a : List (Fin n)) : pack vertex a=bank (a.map vertex) := by
    simp [pack,bank,List.flatMap_map,Function.comp_def]
  have ded (ys : List (Fin n)) : (ys.map vertex).dedup=ys.dedup.map vertex := by
    induction ys with
    | nil=>rfl
    | cons u us ih=>
      by_cases h:u∈us
      · simp [List.dedup_cons_of_mem h,List.dedup_cons_of_mem (List.mem_map_of_mem (f:=vertex) h),ih]
      · have nh:vertex u∉us.map vertex:=fun hh=>by
          obtain ⟨a,ha,eq'⟩:=List.mem_map.mp hh
          exact h ((vertex_injective _ eq') ▸ ha)
        simp [List.dedup_cons_of_notMem h,List.dedup_cons_of_notMem nh,ih]
  rw [eq,FrontDictionary.execute_dictionary,ded,eq]

def machine := thenDo nodesM (thenDo FoldReverse.machine
    (thenDo FrontDictionary.machine FoldReverse.machine))

theorem keys (P : Component n) (h:(PlaneEmbeddingSplice.nodes P).Nodup) :
    (execute machine (pack token (contour P)) []).val=pack vertex ((records P).map Local.name) := by
  rw [machine,thenDo,Compose.exact_result,nodes_ok,Compose.exact_result,
    FoldReverse.exact_reverse,Compose.exact_result,dedup_names,
    FoldReverse.exact_reverse,all_keys P h]

end MostLikelyDelaunay.RotationKeys
