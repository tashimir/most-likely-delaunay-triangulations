-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.BuildTable
import MostLikelyDelaunay.PathBook
import MostLikelyDelaunay.Dimension

namespace MostLikelyDelaunay.BuildArbitrary
open WordMachine BuildCircuit GridForest PlaneEmbeddingForest PlaneEmbeddingInput
open CompilePair (pairWord)
open ForestFromEdges (vertex)
open ForestWalk (tape)
open ParityMatrix (book)

def inputTree (es T : Edges (Fin n)) (v : Fin n) :=
  pairWord (vertex v) (pairWord (tape vertex es) (tape vertex T))

private def prep := (input.L.R.L.apply Dimension.machine).pair
  ((input.L.apply BuildTable.component).pair input.R)
def machine := (prep.apply PathBook.fromPiece).machine

private theorem list_value (P : Component n) (cs : Edges (Fin n)) :
    (PlaneEmbeddingLookupBits.list P cs).val=cs.filterMap (chord P) := by
  induction cs with
  | nil=>rfl
  | cons e cs ih=>
    have a : (PlaneEmbeddingLookupBits.pair P e).val=chord P e:=by
      simp only [PlaneEmbeddingLookupBits.pair,chord,(PlaneEmbeddingLookupBits.point_spec ..).1]
    rw [PlaneEmbeddingLookupBits.list,List.filterMap_cons];cases z:chord P e <;> simp [a,ih,z]

theorem from_forest (es T cs : Edges (Fin n)) (v : Fin n) (deg : ∀ w,(atVertex es w).length=3)
    (sub : ∀ e∈T,e∈es) (forest : Forest T) :
    ∃ P : Component n,(build (seed es) T)[v]=some P ∧
    (execute machine (pairWord (inputTree es T v) (tape vertex cs)) []).val=
      book (rooted P) (cs.filterMap (chord P)) := by
  obtain ⟨P,h,_⟩:=assemble es T deg sub forest v
  have noDup : (PlaneEmbeddingSplice.nodes P).Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro u
    rw [PlaneEmbeddingSize.vertices_exact es T forest v P h u]
    split <;> decide
  have comp : (execute BuildTable.component (inputTree es T v) []).val=VertexContour.piece P := by
    rw [inputTree,BuildTable.at_root es T v deg sub forest]
    simp only [BuildModel.atWord,h,Option.map_some,Option.getD_some]
  refine ⟨P,h,?_⟩
  rw [machine,Wire.correct]
  simp only [prep,val_apply,val_pair,Wire.L,Wire.R,val_side,val_input,proj,Bool.false_eq_true,ite_false,ite_true,comp]
  have pr : part true (part false (inputTree es T v))=tape vertex es := by
    simp only [inputTree,proj,Bool.false_eq_true,ite_false,ite_true]
  rw [pr,Dimension.vertices es deg,PathBook.from_piece P cs noDup,list_value]

def incidences := ((input.pair input.R.L).apply machine).machine

theorem from_incidences (es T : Edges (Fin n)) (v : Fin n) (deg : ∀ w,(atVertex es w).length=3)
    (sub : ∀ e∈T,e∈es) (forest : Forest T) :
    ∃ P : Component n,(build (seed es) T)[v]=some P ∧
      (execute incidences (inputTree es T v) []).val=book (rooted P) (es.filterMap (chord P)) := by
  obtain ⟨P,h,eq⟩:=from_forest es T es v deg sub forest
  refine ⟨P,h,?_⟩
  rw [incidences,Wire.correct]
  simp only [val_apply,val_pair,Wire.L,Wire.R,val_side,val_input]
  have pr : part true (part false (inputTree es T v))=tape vertex es := by
    simp only [inputTree,proj,Bool.false_eq_true,ite_false,ite_true]
  rw [pr,eq]

theorem complete_chords (es T cs : Edges (Fin n)) (v : Fin n)
    (deg : ∀ w,(atVertex es w).length=3) (sub : ∀ e∈T,e∈es) (forest : Forest T)
    (valid : ∀ e∈cs,e∈es ∧ fresh T e ∧ Reach T v e.1 ∧ Reach T v e.2) :
    ∃ P : Component n,(build (seed es) T)[v]=some P ∧
    (execute machine (pairWord (inputTree es T v) (tape vertex cs)) []).val=
      book (rooted P) (cs.filterMap (chord P)) ∧
    (cs.filterMap (chord P)).map (fun c=>(portName P c.1,portName P c.2))=
      cs.map (fun e=>(e,e.swap)) := by
  obtain ⟨P,h,leaves⟩:=assemble es T deg sub forest v
  obtain ⟨Q,hq,run⟩:=from_forest es T cs v deg sub forest
  rw [h] at hq
  cases hq
  refine ⟨P,h,run,?_⟩
  clear run
  induction cs with
  | nil=>rfl
  | cons e cs ih=>
    obtain ⟨inside,openPort,liveFirst,liveLast⟩:=valid e List.mem_cons_self
    have back : fresh T e.swap:=⟨openPort.2,by simpa using openPort.1⟩
    have a:=(leaves e openPort).2 ⟨List.mem_append_left _ inside,((correct T).2.2 ..).2 liveFirst⟩
    have b:=(leaves e.swap back).2 ⟨List.mem_append_right _ (List.mem_map.mpr ⟨e,inside,rfl⟩),((correct T).2.2 ..).2 liveLast⟩
    obtain ⟨c,hc⟩:=chord_defined P e a b
    have names:=chord_names P e c hc
    have rest:=ih (fun x hx=>valid x (.tail _ hx))
    simp only [List.filterMap_cons,hc,List.map_cons,names.1,names.2,rest]

theorem bit_polynomial : ∃ C d : ℕ,∀ x : Word,
    (execute machine x []).val.length+(execute machine x []).cost≤C*(x.length+1)^d := by
  obtain ⟨C,d,h⟩:=WordMachine.cost machine
  exact ⟨C,d,fun x=>by simpa using h x []⟩

end MostLikelyDelaunay.BuildArbitrary
