-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ForestEquality
import MostLikelyDelaunay.PlaneEmbeddingKeys

namespace MostLikelyDelaunay.ForestWalkCore
open WordMachine CompilePair CompileStructural GridForest
open CompileFirst (binary run_binary)
open EmptyMachine (fixed fixed_ok flip flip_run)

def edge (enc : Encoding α) : Encoding (α×α) := prod enc enc
def side (b : Bool) := GraphScan.machine (project b)

theorem access (b : Bool) (u v : Word) : (execute (side b) (pairWord u v) []).val=if b then u else v :=
  project_ok b u v

def feed (p q : Machine) := KeepLeft.machine p (Compose.machine (fixed []) (flip q))
theorem fed (p q : Machine) (x y : Word) : (execute (feed p q) x y).val=(execute q (execute p x y).val []).val := by
  rw [feed,KeepLeft.exact_result,Compose.exact_result,fixed_ok,flip_run]

def node (b : Bool) := Compose.machine (side false) (side b)
theorem node_eq (b : Bool) (x a c : Word) :
    (execute (node b) (pairWord x (pairWord a c)) []).val=if b then a else c := by
  rw [node,Compose.exact_result,access]
  exact access b a c

def assign := feed join (CompileSelect.choose (binary (side true) (node true)
  ForestEquality.machine) (node false) (side true))

theorem assign_exact [DecidableEq α] (enc : Encoding α) (inject : Function.Injective enc) (x : α) (e : α×α) :
    (execute assign (enc x) (edge enc e)).val=enc (rename e.1 e.2 x) := by
  rcases e with ⟨a,b⟩
  let t:=pairWord (enc x) (pairWord (enc a) (enc b))
  have l : (execute (side true) t []).val=enc x := access true _ _
  have r : (execute (node true) t []).val=enc a := node_eq true ..
  have test : (execute (binary (side true) (node true) ForestEquality.machine) t []).val=
      CompileUnary.flag (decide (x=a)) := by
    rw [run_binary,l,r,ForestEquality.exact_eq]
    simp only [inject.eq_iff]
  rw [assign,fed,join_ok]
  change (execute _ t []).val=_
  rw [CompileSelect.selected _ _ _ t _ test,l,
    show (execute (node false) t []).val=enc b from node_eq false ..]
  by_cases yes : x=a <;> simp [rename,yes]

def action [DecidableEq α] (x : α) (e : α×α) := rename e.1 e.2 x

theorem reverse_action [DecidableEq α] (es : Edges α) (x : α) :
    es.reverse.foldl action x=representative es x := by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    cases e with | mk a b =>
      simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
      rfl

theorem pair_size (u v : Word) : (pairWord u v).length=2*u.length+1+v.length := by
  simp [pairWord,Bootstrap.record_size]

end MostLikelyDelaunay.ForestWalkCore
