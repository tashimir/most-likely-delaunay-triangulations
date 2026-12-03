-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ForestWalk

namespace MostLikelyDelaunay.ForestSplitStep
open WordMachine CompileStructural CompilePair CompileLists GridForest
open ForestWalkCore (edge side access feed fed)
open ForestWalk (tape)
open CompileFirst (binary run_binary)
open EmptyMachine (fixed fixed_ok)

def output (enc : Encoding α) (p : Output α) := pairWord (tape enc p.rules.reverse)
  (pairWord (tape enc p.tree) (tape enc p.chords))

def advance [DecidableEq α] (p : Output α) (e : α×α) : Output α :=
  let a:=representative p.rules e.1
  let b:=representative p.rules e.2
  if a=b then ⟨p.rules,p.tree,e::p.chords⟩ else ⟨(a,b)::p.rules,e::p.tree,p.chords⟩

theorem advance_eq [DecidableEq α] (es : Edges α) (e : α×α) :
    advance (splitEdges es) e=splitEdges (e::es) := rfl

private abbrev after := Compose.machine
private def field (p : Machine) (b : Bool) := after p (side b)
private def rules := field (side true) true
private def rest := field (side true) false
private def tree := field rest true
private def chords := field rest false
private def rootOf (b : Bool) := after (binary (field (side false) b) rules join) ForestWalk.machine
private def singleton (p : Machine) := binary p (fixed []) join
private def concat := GraphScan.machine (unpackPass true)
private def longerRules := after (binary rules (singleton (binary (rootOf true) (rootOf false) join)) join) concat
private def make (a b c : Machine) := binary a (binary b c join) join
private def test := binary (rootOf true) (rootOf false) ForestEquality.machine
private def yes := make rules tree (binary (side false) chords join)
private def no := make longerRules (binary (side false) tree join) chords
def machine := feed join (CompileSelect.choose test yes no)

theorem exact_step [DecidableEq α] (enc : Encoding α) (inj : Function.Injective enc) (p : Output α) (e : α×α) :
    (execute machine (output enc p) (edge enc e)).val=output enc (advance p e) := by
  let x:=pairWord (output enc p) (edge enc e)
  let a:=representative p.rules e.1
  let b:=representative p.rules e.2
  have ep : (execute (side false) x []).val=edge enc e := access false ..
  have lr : (execute rules x []).val=tape enc p.rules.reverse := by
    simp only [x,rules,field,Compose.exact_result,access,ite_true,output]
  have lt : (execute tree x []).val=tape enc p.tree := by
    simp only [x,tree,rest,field,Compose.exact_result,access,ite_true,Bool.false_eq_true,ite_false,output]
  have lc : (execute chords x []).val=tape enc p.chords := by
    simp only [x,chords,rest,field,Compose.exact_result,access,ite_true,Bool.false_eq_true,ite_false,output]
  have roots (c : Bool) : (execute (rootOf c) x []).val=enc (if c then a else b) := by
    rw [rootOf,Compose.exact_result,run_binary,field,Compose.exact_result,ep,lr,join_ok]
    change (execute _ (pairWord (execute _ (pairWord _ _) []).val _) []).val=_
    rw [access]
    cases c <;> exact ForestWalk.representative_reverse enc inj ..
  have l : (execute (rootOf true) x []).val=enc a := roots true
  have r : (execute (rootOf false) x []).val=enc b := roots false
  have testEq : (execute test x []).val=CompileUnary.flag (decide (a=b)) := by
    rw [test,run_binary,l,r,ForestEquality.exact_eq]
    simp only [inj.eq_iff]
  rw [machine,fed,join_ok]
  change (execute _ x []).val=_
  rw [CompileSelect.selected _ _ _ x _ testEq]
  by_cases same : a=b
  · have out : advance p e=⟨p.rules,p.tree,e::p.chords⟩:=ite_eq_left same
    simp only [same,decide_true,ite_true,out,yes,make,run_binary,lr,lt,lc,ep,join_ok]
    rfl
  · have out : advance p e=⟨(a,b)::p.rules,e::p.tree,p.chords⟩:=ite_eq_right same
    have longer : (execute longerRules x []).val=tape enc (((a,b)::p.rules).reverse) := by
      rw [longerRules,Compose.exact_result,run_binary,lr,singleton,run_binary,fixed_ok,
        run_binary,l,r,join_ok,join_ok,join_ok]
      rw [show (execute concat _ []).val=_ from append_exact ..,List.reverse_cons]
      exact (pack_append (edge enc) p.rules.reverse [(a,b)]).symm
    simp only [same,decide_false,Bool.false_eq_true,ite_false,out,no,make,run_binary,longer,lt,lc,ep,join_ok]
    rfl

end MostLikelyDelaunay.ForestSplitStep
