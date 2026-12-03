-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BuildCircuit
import MostLikelyDelaunay.CutLookup
import MostLikelyDelaunay.GridDiskLabelTape
import MostLikelyDelaunay.GridNamedCoordinateBits

namespace MostLikelyDelaunay.LayoutRanks
open WordMachine BuildCircuit GridInsertion CompilePair
open CompileUnary (tally flag)
open CompileLists (pack)
open CompileStructural (prod)
open PrecisionWords (cat cat_ok)

abbrev Triple := ℕ × ℕ × ℕ
def tri : Triple → Word := prod tally (prod tally tally)
def row : ℕ × Triple → Word := prod tally tri
def ranks (s : State ℕ) (v : ℕ) : Triple := (s.x v,s.y v,s.birth v)
def keyed (s : State ℕ) (v : ℕ) := (v,ranks s v)
def tape (active : List ℕ) (s : State ℕ) := pairWord (tally s.time) (pack row (active.map (keyed s)))
def instr (p : Step ℕ) := tri (p.vertex,p.left,p.right)
def K (w : Word) : Wire := ⟨fun _=>w,EmptyMachine.fixed w,fun a=>EmptyMachine.fixed_ok w a []⟩
def succ (a : Wire) : Wire := ⟨fun w=>true::a.val w,cat (K [true]).machine a.machine,fun w=>by
  rw [cat_ok,a.correct,(K [true]).correct];rfl⟩

theorem inj : Function.Injective tally := by
  intro i j eq;simpa only [tally,List.length_replicate] using congrArg List.length eq

private def firstRow : Wire :=
  let v:=input.R
  v.pair ((v.test input.L.R (K [true]) (K [])).pair ((v.test input.L.L (K [true]) (K [])).pair (K [])))

private theorem initialRow (d : ℕ×ℕ) (v : ℕ) :
    (execute firstRow.machine (pairWord (pairWord (tally d.1) (tally d.2)) (tally v)) []).val=
      row (keyed (State.init d.1 d.2) v) := by
  rw [firstRow.correct]
  simp only [firstRow,Wire.L,Wire.R,val_pair,val_test,val_side,val_input,proj,ite_true,Bool.false_eq_true,
    ite_false,inj.eq_iff,K,row,prod,tri,keyed,ranks,State.init]
  split <;> split <;> rfl

private def initial := (K (tally 2)).pair (input.apply (MapEnv.machine firstRow.machine))
def start := initial.machine
theorem start_ok (d : ℕ×ℕ) (active : List ℕ) :
    (execute start (pairWord (pairWord (tally d.1) (tally d.2)) (pack tally active)) []).val=
      tape active (State.init d.1 d.2) := by
  rw [start,initial.correct]
  simp only [initial,val_pair,val_apply,val_input,K,tape]
  exact congrArg (pairWord (tally 2)) (MapEnv.exact_map (prod tally tally) tally row
    (fun e=>keyed (State.init e.1 e.2)) firstRow.machine initialRow d active)

theorem lookup (s : State ℕ) (es : List ℕ) (v : ℕ) (hv : v∈es) :
    (es.map (keyed s)).lookup v=some (ranks s v) := by
  induction es with
  | nil=>simp at hv
  | cons a as ih=>
    by_cases eq:v=a
    · subst a;simp [keyed]
    · have h:v∈as:= (List.mem_cons.mp hv).resolve_left eq
      have bit : (v == a)=false := beq_eq_false_iff_ne.mpr eq
      simpa [List.lookup_cons,keyed,bit] using ih h

end MostLikelyDelaunay.LayoutRanks
