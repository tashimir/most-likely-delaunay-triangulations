-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingBuildBits
import MostLikelyDelaunay.BuildStep
import MostLikelyDelaunay.BuildBounds
import MostLikelyDelaunay.MachineBuildTrace
import MostLikelyDelaunay.ContourJoin
import MostLikelyDelaunay.Seeds

namespace MostLikelyDelaunay.BuildTable
open WordMachine BuildCircuit CompilePair CompileStructural CompileLists
open ForestWalk (tape)
open ForestWalkCore (edge)
open ForestFromEdges (vertex vertex_injective)
open BuildRows BuildModel
open VertexContour (piece)
open GridForest PlaneEmbeddingForest

private theorem suffix {α : Type} (pre rest : Edges α) (hf : Forest (pre++rest)) : Forest rest := by
  induction pre with
  | nil=>exact hf
  | cons e pre ih=>
    change Forest (e::(pre++rest)) at hf
    cases hf with | join _ _ ok _=>exact ih ok

def iter := MachineBuildTrace.reversing (BuildStep.machine ContourJoin.machine) BuildBounds.width

theorem exact_components (es T : Edges (Fin n)) (deg : ∀ v,(atVertex es v).length=3)
    (sub : ∀ x∈T,x∈es) (forest : Forest T) :
    (execute iter (pairWord (pack row (rows es [])) (tape vertex T)) []).val=pack row (rows es T) := by
  apply MachineBuildTrace.right (edge vertex) _ _ T (fun ts=>pack row (rows es ts))
  · intro pre x tail eq
    exact BuildStep.exact_step ContourJoin.machine (fun _=>ContourJoin.exact_join) es tail x deg
      (fun e h=>sub e (eq ▸ List.mem_append_right pre h)) (suffix pre (x::tail) (eq ▸ forest))
  · intro pre tail eq
    exact BuildBounds.room es T pre tail deg (suffix pre tail (eq ▸ forest)) eq

private theorem seeds (es : Edges (Fin n)) :
    (execute Seeds.machine (tape vertex es) []).val=pack row (rows es []) := by
  rw [Seeds.exact_seed_rows,seed_rows]
  generalize darts es=ds
  induction ds with
  | nil=>rfl
  | cons e ds ih=>
    change pairWord _ (pack Seeds.row (ds.map _))=pairWord _ (pack row (ds.map _))
    rw [ih]
    rfl

private def init := (input.L.apply Seeds.machine).pair input.R
def machine := Compose.machine init.machine iter

theorem from_forest (es T : Edges (Fin n)) (deg : ∀ v,(atVertex es v).length=3)
    (sub : ∀ x∈T,x∈es) (forest : Forest T) :
    (execute machine (pairWord (tape vertex es) (tape vertex T)) []).val=pack row (rows es T) := by
  rw [machine,Compose.exact_result,init.correct]
  simp only [init,val_pair,val_apply,Wire.L,Wire.R,val_side,val_input,proj,ite_true,Bool.false_eq_true,ite_false,seeds]
  exact exact_components es T deg sub forest

def component := ((input.L.pair (input.R.apply machine)).apply (CutLookup.machine [])).R.machine

theorem at_root (es T : Edges (Fin n)) (v : Fin n) (deg : ∀ v,(atVertex es v).length=3)
    (sub : ∀ x∈T,x∈es) (forest : Forest T) :
    (execute component (pairWord (vertex v) (pairWord (tape vertex es) (tape vertex T))) []).val=atWord es T v := by
  let lookupM:=(input.L.pair (input.R.apply machine)).apply (CutLookup.machine [])
  change (execute lookupM.R.machine _ []).val=_
  rw [Wire.correct]
  simp only [lookupM,val_apply,val_pair,Wire.R,Wire.L,val_side,val_input,proj,ite_true,Bool.false_eq_true,ite_false,
    from_forest es T deg sub forest]
  have h:=CutLookup.exact_some vertex (vertex_injective n) value v (rows es T) _ (lookup es T deg v) []
  rw [show (execute (CutLookup.machine []) (pairWord (vertex v) (pack row (rows es T))) []).val=
    pairWord (vertex (key T v)) (atWord es T v) from h]
  exact proj false _ _

theorem retained (es : Edges (Fin n)) (v : Fin n) (deg : ∀ w,(atVertex es w).length=3) :
    ∃ P : Component n,(PlaneEmbeddingInput.blocks es)[v]=some P ∧
    (execute component (pairWord (vertex v) (pairWord (tape vertex es) (tape vertex (splitEdges es).tree))) []).val=piece P := by
  let T:=(splitEdges es).tree
  have f:Forest T:=(correct es).1
  have sub : ∀ x∈T,x∈es:=fun x hx=>(partition es).mem_iff.mp (List.mem_append_left _ hx)
  obtain ⟨P,h,_⟩:=assemble es T deg sub f v
  refine ⟨P,h,?_⟩
  rw [at_root es T v deg sub f]
  simp only [atWord,h,Option.map_some,Option.getD_some]

theorem reference (es T : Edges (Fin n)) (v : Fin n) (deg : ∀ w,(atVertex es w).length=3)
    (sub : ∀ x∈T,x∈es) (forest : Forest T) :
    (execute component (pairWord (vertex v) (pairWord (tape vertex es) (tape vertex T))) []).val=
      (((PlaneEmbeddingBuildBits.run es T).val[v]).map piece).getD [] := by
  rw [at_root es T v deg sub forest,PlaneEmbeddingBuildBits.run_value]
  rfl

theorem bit_polynomial :
    ∃ C d : ℕ,∀ x : Word,(execute component x []).val.length+(execute component x []).cost≤C*(x.length+1)^d := by
  obtain ⟨C,d,h⟩:=WordMachine.cost component
  exact ⟨C,d,fun x=>by simpa only [List.length_nil,Nat.add_zero] using h x []⟩

end MostLikelyDelaunay.BuildTable
