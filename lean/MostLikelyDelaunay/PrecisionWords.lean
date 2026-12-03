-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.PrecisionBinary
import MostLikelyDelaunay.CompileFirst

namespace MostLikelyDelaunay.PrecisionWords
open WordMachine GraphScan CompilePair

def mk (l r : Machine) := CompileFirst.binary l r join

theorem mk_ok (l r : Machine) (x : Word) : (execute (mk l r) x []).val =
    pairWord (execute l x []).val (execute r x []).val := by rw [mk,CompileFirst.run_binary,join_ok]

def cat (l r : Machine) := Compose.machine (mk l r) (GraphScan.machine (CompileLists.unpackPass true))

theorem cat_ok (l r : Machine) (x : Word) : (execute (cat l r) x []).val =
    (execute l x []).val++(execute r x []).val := by rw [cat,Compose.exact_result,mk_ok,CompileLists.append_exact]

def recWord (l : Machine) := Compose.machine l join

theorem rec_ok (l : Machine) (x : Word) : (execute (recWord l) x []).val =
    TMRegisterScan.record (execute l x []).val := by
  rw [recWord,Compose.exact_result,join_ok,pairWord,List.append_nil]

def get (side : Bool) (p : Machine) := Compose.machine p (GraphScan.machine (project side))

theorem get_ok (side : Bool) (p : Machine) (x l r : Word)
    (h : (execute p x []).val=pairWord l r) : (execute (get side p) x []).val=if side then l else r := by
  rw [get,Compose.exact_result,h,project_ok]

end MostLikelyDelaunay.PrecisionWords
