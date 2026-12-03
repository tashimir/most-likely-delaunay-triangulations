-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CompileUnary
import MostLikelyDelaunay.CompileLists

namespace MostLikelyDelaunay.CompileCutoff
open WordMachine FaceCost CompileStructural CompileUnary
open ParamArithmetic
open scoped ParamArithmetic

def lift₂ [Width X] [Width Y] [Width Z] [Width T] {a : Encoding X}
    {b : Encoding Y} {c : Encoding Z} {d : Encoding T} {f : Code X Y} {g : Code X Z}
    (nf : Native a b f) (ng : Native a c g) (op : Code (Y × Z) T)
    (m : Machine) (h : ∀ y z, (execute m (b y) (c z)).val=d (op.val (y,z))) :
    Native a d (Code.compose op (Code.pair f g)) where
  machine := KeepLeft.machine ng.machine (Compose.machine nf.machine m)
  correct x := by rw [KeepLeft.exact_result,ng.correct,Compose.exact_result,
    nf.correct,h]; rfl

def times [Width X] {a : Encoding X} {f g : Code X ℕ} (u : Native a tally f) (v : Native a tally g) :
    Native a tally (mulN f g) := lift₂ u v product productMachine product_exact

def power [Width X] {a : Encoding X} {f : Code X ℕ} (u : Native a tally f) :
    (d : ℕ) → Native a tally (powN f d)
  | 0 => fixed a tally 1
  | d+1 => times (power u d) u

def plusCode [Width X] {a : Encoding X} {f g : Code X ℕ} (u : Native a tally f) (v : Native a tally g) :
    Native a tally (addN f g) where
  machine := Compose.machine (pair u v).machine (GraphScan.machine (CompileLists.unpackPass true))
  correct x := by
    rw [Compose.exact_result,(pair u v).correct]
    change (execute _ (CompilePair.pairWord (tally (f.val x)) (tally (g.val x))) []).val = _
    rw [CompileLists.append_exact]
    exact (List.replicate_add _ _ _).symm

def leCode [Width X] {a : Encoding X} {f g : Code X ℕ} (u : Native a tally f) (v : Native a tally g) :
    Native a flag (ParamCutoff.testLE f g) :=
  lift₂ u v ParamCutoff.cmp compareMachine compare_exact

private def andControl : Stacks.Code 1 := fun (q,x,r,_) =>
  if q=0 then some ⟨1,.keep,.keep,.keep,some ((x.getD false) && (r.getD false))⟩ else none

private def andMachine := TMTable.compile (Stacks.control andControl) 1

private theorem and_ok (b c : Bool) : (execute andMachine (flag b) (flag c)).val=flag (b&&c) := by
  let i : Stacks.Instruction 1 := ⟨1,.keep,.keep,.keep,some (b&&c)⟩
  have path := Stacks.Steps.more (g:=andControl) (f:=Stacks.initial 1 (flag b) (flag c))
    (i:=i) rfl (.done _)
  exact Stacks.execute_stack andControl 1 _ _ path rfl (by simp [flag])

def both [Width X] {a : Encoding X} {f g : Code X Bool} (u : Native a flag f) (v : Native a flag g) :
    Native a flag (Code.boolAnd f g) := lift₂ u v _ andMachine and_ok

def fraction : Encoding (ℕ × ℕ) := prod tally tally
def candidate : Encoding ((ℕ × ℕ) × ℕ) := prod fraction tally

def lhs (A q : ℕ) := power (times (fixed fraction tally A) (second tally tally)) q

def limit (lo A q : ℕ) := plusCode (fixed fraction tally lo) (lhs A q)

def test (lo A p q : ℕ) :=
  let f := first fraction tally
  let j := second fraction tally
  both (leCode (fixed candidate tally lo) j)
    (leCode (compose (lhs A q) f) (times (compose (power (first tally tally) q) f) (power j p)))

theorem upper (lo A q u v : ℕ) :
    (execute (limit lo A q).machine (fraction (u,v)) []).val = tally (lo+(A*v)^q) := by
  rw [(limit lo A q).correct]
  change tally (lo+(powN (mulN (Code.constC A) Code.sndC) q).val (u,v))=_
  rw [powN_val];rfl

theorem exact_test (lo A p q u v j : ℕ) :
    (execute (test lo A p q).machine (candidate ((u,v),j)) []).val =
      flag (decide (lo≤j) && decide ((A*v)^q≤u^q*j^p)) := by
  rw [(test lo A p q).correct]
  change flag (decide (lo≤j) && decide ((powN (mulN (Code.constC A) Code.sndC) q).val (u,v) ≤
    (powN (Code.fstC : Code (ℕ×ℕ) ℕ) q).val (u,v)*(powN (Code.sndC : Code ((ℕ×ℕ)×ℕ) ℕ) p).val ((u,v),j)))=_
  simp only [powN_val]
  rfl

end MostLikelyDelaunay.CompileCutoff
