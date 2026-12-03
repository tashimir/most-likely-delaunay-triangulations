-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ComponentBooks

namespace MostLikelyDelaunay.Components
open WordMachine BuildCircuit GridForest PlaneEmbeddingForest
open ForestFromEdges (vertex)
open CompileLists (pack)
open CompilePair (pairWord)
open FromEdges (dataWord)

def query (p : Machine) := ((input.R.L.pair input.L).apply p).machine
def machine (p : Machine) := ((input.pair (input.apply ComponentBooks.machine)).apply
  (MapEnv.machine (query p))).machine

theorem each (p : Machine) (es : Edges (Fin n)) (deg : ∀ u,(atVertex es u).length=3)
    (answer : Fin n→Word)
    (localRun : ∀ v∈GridDiskPacked.roots es,(execute p (RotationAssembly.word es v) []).val=answer v) :
    (execute (machine p) (dataWord es) []).val=pack answer (GridDiskPacked.roots es) := by
  let rs:=GridDiskPacked.roots es
  let r:=rs.attach
  have enc (f : Fin n→Word) : pack (fun v : {v // v∈rs}=>f v.val) r=pack f rs := by
    change (r.flatMap (fun v=>TMRegisterScan.record (f v.val)))=_
    change _=rs.flatMap (fun v=>TMRegisterScan.record (f v))
    rw [←List.flatMap_map (g:=fun v=>TMRegisterScan.record (f v))]
    simp [r]
  have point (v : {v // v∈rs}) :
      (execute (query p) (pairWord (dataWord es) (ComponentBooks.entry es v.val)) []).val=answer v.val := by
    rw [query,Wire.correct]
    simp only [ComponentBooks.entry,val_apply,val_pair,Wire.L,Wire.R,val_side,val_input,proj,
      Bool.false_eq_true,ite_false,ite_true]
    exact localRun v v.property
  rw [machine,Wire.correct,val_apply,val_pair,val_input,val_apply,val_input,ComponentBooks.from_forest es deg]
  change (execute _ (pairWord (dataWord es) (pack (ComponentBooks.entry es) rs)) []).val=pack answer rs
  rw [←enc (ComponentBooks.entry es),←enc answer]
  have h:=MapEnv.exact_map (fun (_:Unit)=>dataWord es) (fun v : {v // v∈rs}=>ComponentBooks.entry es v.val)
    (fun v : {v // v∈rs}=>answer v.val) (fun _ v=>v) (query p) (fun _ v=>point v) () r
  simpa using h

end MostLikelyDelaunay.Components
