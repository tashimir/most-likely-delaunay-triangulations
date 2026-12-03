-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RankBounds
import MostLikelyDelaunay.RankStep

set_option linter.unusedSimpArgs false

namespace MostLikelyDelaunay.RankRun
open GridInsertion WordMachine LayoutRanks
open CompileLists (pack)
open Fold (state)

def machine := Fold.machine RankStep.machine RankBounds.width

theorem run (active : List ℕ) (s : State ℕ) (fit : GridNamedCoordinateBits.small s) (ps : List (Step ℕ))
    (h : ∀ p∈ps,p.left∈active ∧ p.right∈active) :
    (execute machine (state (tape active) instr s ps) []).val=tape active (s.build ps) := by
  let item (p : {p // p∈ps}) := instr p.val
  let grow (v : State ℕ) (p : {p // p∈ps}) := v.grow p.val
  have encode (xs : List {p // p∈ps}) : pack item xs=pack instr (xs.map Subtype.val) := by
    simp [item,pack,List.flatMap_map,Function.comp_def]
  have built (v : State ℕ) (xs : List {p // p∈ps}) : xs.foldl grow v=v.build (xs.map Subtype.val) := by
    simp [grow,State.build,List.foldl_map,Function.comp_def]
  have clearAttach : ps.attach.map Subtype.val=ps:=by simp
  have hs:=Fold.exact_fold (tape active) item grow RankStep.machine RankBounds.width
    (fun v p=>RankStep.advance active v p.val (h p.val p.property).1 (h p.val p.property).2)
    s ps.attach (fun pre rest eq=>by
      have b:=RankBounds.bounds active s fit (pre.map Subtype.val) (rest.map Subtype.val)
      have split : ps=(pre.map Subtype.val)++(rest.map Subtype.val) := by
        simpa using congrArg (List.map Subtype.val) eq
      rw [←split] at b
      simpa only [built,state,encode,clearAttach,List.length_attach] using b)
  simp only [state,encode,built,clearAttach] at hs
  exact hs

end MostLikelyDelaunay.RankRun
