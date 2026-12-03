-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PathIndex
import MostLikelyDelaunay.PathRoute
import MostLikelyDelaunay.MapEnv

namespace MostLikelyDelaunay.PathExpand
open WordMachine GraphScan CompilePair CompileLists Fold
open PathRoute PathIndex
open PrecisionWords (mk mk_ok cat cat_ok recWord rec_ok)
open EmptyMachine (fixed fixed_ok)
open CompileFirst (binary run_binary)
open CompileUnary (tally)
open TMRegisterScan (record)
open PlaneEmbeddingInput PlaneEmbeddingForest PlaneEmbeddingSplice PlaneEmbeddingTree
open ParityPaths (path index)

def fragment (N : ℕ) (w : Word) := true::w.headD false::record (execute PathIndex.machine (tally N) w.tail).val
private def suffix := thenDo (side false) (GraphScan.machine PathScan.shift)
private def direction := thenDo (side false) (GraphScan.machine PathScan.peek)
def segment := cat (fixed [true]) (cat direction (recWord (binary (side true) suffix PathIndex.machine)))

theorem segment_ok (N : ℕ) (w : Word) :
    (execute segment (pairWord (tally N) w) []).val=fragment N w := by
  simp only [segment,cat_ok,fixed_ok,direction,suffix,thenDo,Compose.exact_result,halves,
    Bool.false_eq_true,ite_true,ite_false,PathScan.head_ok,PathScan.tail_ok,rec_ok,run_binary]
  rfl

private theorem strip (x w : Word) : scan (unpackPass false) 0 (record x++w)=x++scan (unpackPass false) 0 w := by
  induction x with
  | nil=>rfl
  | cons b bs ih=>exact congrArg (b::·) ih

private theorem flatten_bits (xs : List Word) :
    (execute (GraphScan.machine (unpackPass false)) (pack id xs) []).val=xs.flatten := by
  rw [execute_scan]
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    change scan _ 0 (record a++pack id xs)=_
    rw [strip,ih,List.flatten_cons]

def expansion (N : ℕ) (xs : List Word) := xs.flatMap (fragment N)++false::List.replicate N false
def machine := cat (thenDo (MapEnv.machine segment) (GraphScan.machine (unpackPass false)))
  (cat (fixed [false]) (thenDo (side true) (GraphScan.machine zeroPass)))

theorem exact_expand (N : ℕ) (xs : List Word) :
    (execute machine (pairWord (tally N) (pack id xs)) []).val=expansion N xs := by
  rw [machine,cat_ok,cat_ok,fixed_ok,thenDo,Compose.exact_result,Compose.exact_result,
    MapEnv.exact_map tally id id fragment segment segment_ok,flatten_bits,halves,ite_eq_left rfl,zeros]
  rfl

theorem extend (n : ℕ) (v : Fin (n+1)) (b : Bool) (s : List Word) :
    expansion (n+1) ((b::tally v.val)::s)=
      ParityPaths.branch b (index (n+1) v) (expansion (n+1) s) := by
  simp only [expansion,List.flatMap_cons,fragment,List.headD_cons,List.tail_cons,onehot,
    List.cons_append,ParityPaths.branch,List.append_assoc]

theorem in_branch (b : Branch (Fin n) (Port n)) (i : Leaf (shape b)) :
    expansion (n+1) (route b i)=path (shape b) i := by
  induction b with
  | tip _=>rfl
  | node v l r hl hr=>
    cases i with
    | inl a=>exact (extend n v.castSucc false _).trans (congrArg (ParityPaths.branch false (index (n+1) v.castSucc)) (hl a))
    | inr a=>exact (extend n v.castSucc true _).trans (congrArg (ParityPaths.branch true (index (n+1) v.castSucc)) (hr a))

theorem at_root (P : Component n) (i : Leaf (rooted P)) :
    expansion (n+1) (rootRoute P i)=path (rooted P) i := by
  cases i with
  | inl a=>
    exact (extend n (Fin.last n) false _).trans
      (congrArg (ParityPaths.branch false (index _ (Fin.last n))) (in_branch P.1 a))
  | inr a=>
    exact (extend n (Fin.last n) true _).trans
      (congrArg (ParityPaths.branch true (index _ (Fin.last n))) (in_branch P.2 a))

end MostLikelyDelaunay.PathExpand
