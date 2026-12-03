-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CompileMap
import MostLikelyDelaunay.CellsTranslate

namespace MostLikelyDelaunay.CompileSiteRows
open WordMachine FaceCost GridCurves Separate
open CompileStructural (Encoding Native)
open CompileLists (pack)
open CellsTranslate (Row Tagged)
open CompilePair (project pairWord)

def rowEnc (a : Encoding Point) : Encoding Row :=
  CompileStructural.prod (pack a) (pack a)
def tagEnc (rat : Encoding ℚ) (a : Encoding Point) : Encoding Tagged :=
  CompileStructural.prod rat (rowEnc a)

def column (left : Bool) : Row → List Point := fun r => if left then r.1 else r.2

def selectColumn (left : Bool) :=
  Compose.machine (CompileMap.machine (project false))
    (Compose.machine (CompileMap.machine (project left))
      (GraphScan.machine (CompileLists.unpackPass false)))

private theorem readProj (left : Bool) (x y : Word) :
    GraphScan.scan (project left) 0 (pairWord x y) = if left then x else y :=
  (GraphScan.execute_scan _ _ []).symm.trans (CompilePair.project_ok left x y)

theorem selection (left : Bool) (rat : Encoding ℚ) (a : Encoding Point) (xs : List Tagged) :
    (execute (selectColumn left) (pack (tagEnc rat a) xs) []).val =
      pack a ((xs.map (fun x=>column left x.2)).flatten) := by
  have dropTag (x : Tagged) : GraphScan.scan (project false) 0 (tagEnc rat a x)=rowEnc a x.2 :=
    readProj false _ _
  have col (r : Row) : GraphScan.scan (project left) 0 (rowEnc a r) = pack a (column left r) := by
    cases left <;> exact readProj _ _ _
  unfold selectColumn
  rw [Compose.exact_result,CompileMap.run_encoded _ _ _ _ dropTag,
      Compose.exact_result,CompileMap.run_encoded _ _ _ _ col]
  simpa only [List.map_map,Function.comp_def,CompileLists.flatten,concatC] using
    (CompileLists.flatten a).correct ((xs.map Prod.snd).map (column left))

def allData (rat : Encoding ℚ) (a : Encoding Point) :
    Native (pack (tagEnc rat a)) (pack a) CellsTranslate.allData := by
  let f := CellsTranslate.project (Code.left Code.sndC)
  let g := CellsTranslate.project (Code.right Code.sndC)
  let nf : Native (pack (tagEnc rat a)) (pack a) f :=
    ⟨selectColumn true,fun x=>selection true rat a x⟩
  let ng : Native (pack (tagEnc rat a)) (pack a) g :=
    ⟨selectColumn false,fun x=>selection false rat a x⟩
  exact CompileStructural.compose (CompileLists.append a) (CompileStructural.pair nf ng)

end MostLikelyDelaunay.CompileSiteRows
