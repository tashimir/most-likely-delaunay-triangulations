-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.TapeCopy
import MostLikelyDelaunay.Compose

namespace MostLikelyDelaunay.KeepLayout
open WordMachine Registers RegisterLayout RegisterLink SimulatorPipeline

def inputCopy : Layout 3 27 where
  index:=![0,14,26]
  slot:=![some 0,none,none,none,none,none,none,none,none,none,none,none,none,none,some 1,none,none,none,none,none,none,none,none,none,none,none,some 2]
  find:=by decide

def leftBank : Layout 14 27 where
  index:=![0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  slot:=![some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,none,none,none,none,none,none,none,none,none,none,none,none,none]
  find:=by decide

def rightBank : Layout 13 27 where
  index:=![14,15,16,17,18,19,20,21,22,23,24,25,26]
  slot:=![none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12]
  find:=by decide

def buffer : Layout 2 27 where
  index:=![13,15]
  slot:=![none,none,none,none,none,none,none,none,none,none,none,none,none,some 0,none,some 1,none,none,none,none,none,none,none,none,none,none,none]
  find:=by decide

def one (j : Fin 27) (w : Word) (h : Fin 27) :=if h=j then w else []

def before (x r : Word) :=region inputCopy (TapeCopy.view 0 x [] [] []) (one 1 r)
def copied (x r : Word) :=region inputCopy (TapeCopy.view 1 x x [] []) (one 1 r)
def leftFrame {s} (f : Frame s 13) (u x : Word) := region leftBank (RegisterCall.store f u []) (one 14 x)

def midFrame (words : Fin 27→Word) (u v : Word) :=
  region buffer (RegisterCall.buffers (k:=0) Fin.elim0 u v []) words

def copy :=place inputCopy TapeCopy.code
def callLeft (p : Machine) :=place leftBank (RegisterCall.capture (SimulatorPipeline.code p))
def pass :=place buffer (RegisterCall.reverseOnto 0)
def callRight (q : Machine) :=place rightBank (SimulatorPipeline.code q)

theorem copy_entry (x r : Word) : before x r=Driver.first 1 25 x r := by
  apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame 1 27));funext j;fin_cases j <;> rfl

theorem left_entry (p : Machine) (x r : Word) :
    renameFrame (fun _=>0) (copied x r)=leftFrame (SimulatorPipeline.first p x r) [] x := by
  apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame (allStates p) 27));funext j;fin_cases j <;> rfl

theorem middle_entry {s} (f : Frame s 13) (u x : Word) :
    renameFrame (fun _=>0) (leftFrame f u x)=midFrame (leftFrame f u x).words u [] := by
  apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame 1 27));funext j;fin_cases j <;> rfl

theorem right_entry {s} (q : Machine) (f : Frame s 13) (u x : Word) :
    let v:=midFrame (leftFrame f u x).words [] u.reverse
    renameFrame (fun _=>0) v=region rightBank (SimulatorPipeline.first q x u.reverse) v.words := by
  dsimp only
  apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame (allStates q) 27));funext j;fin_cases j <;> rfl

end MostLikelyDelaunay.KeepLayout
