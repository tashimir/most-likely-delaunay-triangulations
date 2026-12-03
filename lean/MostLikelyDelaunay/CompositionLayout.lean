-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.RegisterLayout
import MostLikelyDelaunay.RegisterCall
import MostLikelyDelaunay.NativePipeline

namespace MostLikelyDelaunay.CompositionLayout
open WordMachine Registers RegisterLayout RegisterLink SimulatorPipeline

def leftBank : Layout 14 27 where
  index:=![0,2,3,4,5,6,7,8,9,10,11,12,13,14]
  slot:=![some 0,none,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,none,none,none,none,none,none,none,none,none,none,none,none]
  find:=by decide

def rightBank : Layout 13 27 where
  index:=![15,1,16,17,18,19,20,21,22,23,24,25,26]
  slot:=![none,some 1,none,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12]
  find:=by decide

def buffer : Layout 2 27 where
  index:=![14,15]
  slot:=![none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 1,none,none,none,none,none,none,none,none,none,none,none]
  find:=by decide

def seed (r : Word) (j : Fin 27) : Word :=if j=1 then r else []

def leftFrame {s} (f : Frame s 13) (u r : Word) := region leftBank (RegisterCall.store f u []) (seed r)

def midFrame (words : Fin 27→Word) (u v : Word) :=
  region buffer (RegisterCall.buffers (k:=0) Fin.elim0 u v []) words

def callLeft (p : Machine) :=place leftBank (RegisterCall.capture (SimulatorPipeline.code p))
def pass :=place buffer (RegisterCall.reverseOnto 0)
def callRight (q : Machine) :=place rightBank (SimulatorPipeline.code q)

theorem left_entry (p : Machine) (x r : Word) :
    leftFrame (SimulatorPipeline.first p x []) [] r=Driver.first (allStates p) 25 x r := by
  apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame (allStates p) 27))
  funext j
  fin_cases j <;> rfl

theorem middle_entry {s} (f : Frame s 13) (u r : Word) :
    renameFrame (fun _=>0) (leftFrame f u r)=midFrame (leftFrame f u r).words u [] := by
  apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame 1 27))
  funext j
  fin_cases j <;> rfl

theorem right_entry {s} (q : Machine) (f : Frame s 13) (u r : Word) :
    let v:=midFrame (leftFrame f u r).words [] u.reverse
    renameFrame (fun _=>0) v=region rightBank (SimulatorPipeline.first q u.reverse r) v.words := by
  dsimp only
  apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame (allStates q) 27))
  funext j
  fin_cases j <;> rfl

end MostLikelyDelaunay.CompositionLayout
