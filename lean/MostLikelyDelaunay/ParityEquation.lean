-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ParityPaths
import MostLikelyDelaunay.CompileFirst

namespace MostLikelyDelaunay.ParityEquation
open WordMachine StackTape TMTable PlaneEmbeddingXor PlaneEmbeddingTree PlaneEmbeddingChords
open CompileFirst (binary run_binary)
open CompilePair (pairWord)
open EliminationRows (wire)

def chord (t : PlaneEmbeddingTree.Tree n) (e : Chord t) := pairWord (ParityPaths.path t e.1) (ParityPaths.path t e.2)

def addBits : Stacks.Code 0 := fun (_,x,r,_)=>do
  let b←x
  let c←r
  return ⟨0,.pop,.pop,.keep,some (xor b c)⟩

private def f (x r o : Word) : Stacks.Frame 0 :=⟨0,x,r,[],o⟩

private theorem add_steps (n : ℕ) (a b : Row n) (o : Word) :
    Stacks.Steps addBits (n+1) (f (wire n a) (wire n b) o)
      (f [] [] ((wire n (plus n a b)).reverse++o)) := by
  induction n generalizing o with
  | zero=>exact .more rfl (.done _)
  | succ n ih=>
    have go:=Stacks.Steps.more (g:=addBits) (f:=f (wire (n+1) a) (wire (n+1) b) o)
      (i:=⟨0,.pop,.pop,.keep,some (xor a.1 b.1)⟩) rfl (ih a.2 b.2 (xor a.1 b.1::o))
    simpa only [wire,plus,List.reverse_cons,List.append_assoc,List.singleton_append] using go

def add := compile (Stacks.control addBits) 1

theorem add_ok (n : ℕ) (a b : Row n) : (execute add (wire n a) (wire n b)).val=wire n (plus n a b) := by
  apply (Stacks.execute_stack addBits 1 _ _ (add_steps n a b []) rfl ?_).trans
  · simp [f]
  · simp [EliminationRows.wire_length];omega

private def proj (i : Bool) := GraphScan.machine (CompilePair.project i)
private def part (e i : Bool) := Compose.machine (proj e) (proj i)
private def cmp (a b : Bool) := binary (part true a) (part false b) ParityPaths.machine

private def which {α : Type} (d : Bool) (p : α×α) := if d then p.1 else p.2

private theorem get (e i : Bool) (t : PlaneEmbeddingTree.Tree n) (a b : Chord t) :
    (execute (part e i) (pairWord (chord t a) (chord t b)) []).val=
      ParityPaths.path t (which i (which e (a,b))) := by
  have pr (d : Bool) (u v : Word) :
      (execute (proj d) (pairWord u v) []).val=if d then u else v:=CompilePair.project_ok d u v
  rw [part,Compose.exact_result,pr]
  cases e <;> cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true,which] <;> exact pr _ _ _

private theorem comparison (i j : Bool) (t : PlaneEmbeddingTree.Tree n) (a b : Chord t) :
    (execute (cmp i j) (pairWord (chord t a) (chord t b)) []).val=
      wire n (pairRow t (which i a) (which j b)) := by
  rw [cmp,run_binary,get,get]
  exact ParityPaths.exact_pair t _ _

def machine := binary (binary (cmp true true) (cmp false true) add)
  (binary (cmp true false) (cmp false false) add) add

theorem equation_ok (t : PlaneEmbeddingTree.Tree n) (a b : Chord t) :
    (execute machine (pairWord (chord t a) (chord t b)) []).val=wire n (equation t a b) := by
  rw [machine,run_binary,run_binary,run_binary,comparison,comparison,comparison,comparison,add_ok,add_ok,add_ok]
  rfl

theorem time : ∃ c d : ℕ, ∀ x : Word,(execute machine x []).cost≤c*(x.length+1)^d := by
  obtain ⟨c,d,h⟩:=WordMachine.cost machine
  exact ⟨c,d,fun x=>by have l:=h x [];simp only [List.length_nil,Nat.add_zero] at l;omega⟩

end MostLikelyDelaunay.ParityEquation
