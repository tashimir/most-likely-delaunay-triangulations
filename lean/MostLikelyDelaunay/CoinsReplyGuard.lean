-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.CoinsReply
import MostLikelyDelaunay.TMBranch
import MostLikelyDelaunay.RandomizedBridge

namespace MostLikelyDelaunay.CoinsReply
open WordMachine TMTable TMCall Stacks TMBranch

private def discard (accept : Bool) : Code 1 := fun (q,_,_,_) =>
  if q=0 then some ⟨1,.keep,.keep,.pop,if accept then none else some false⟩ else none

private theorem discard_ok (b : Bool) (x r out : Word) :
    Contract (fromStacks (discard b)) 2 ⟨x,r,[b],out⟩
      ⟨x,r,[],if b then out else false::out⟩ := by
  cases b <;> apply of_steps _ _ _ (i:=1) (n:=1) <;> first | exact .more rfl (.done _) | rfl

private def flag (h : Heads) := h.2.2==some true

def guarded (next : Routine) := seq (fromStacks code)
  (choose flag (seq (fromStacks (discard true)) next) (fromStacks (discard false)))

theorem reject (next : Routine) (x r out : Word) (miss : (FaceWire.decode x).val=none) :
    Contract (guarded next) (4*(x.length+1)+4) ⟨x,r,[],out⟩ ⟨x,r,[],false::out⟩ := by
  have guard:=native_check x r out
  rw [miss] at guard
  have branch:=choose_false flag (seq (fromStacks (discard true)) next) _ (by rfl) (discard_ok false x r out)
  exact guard.seq branch

theorem proceed (next : Routine) (x r out : Word) {fs n y} (good : (FaceWire.decode x).val=some fs)
    (cont : Contract next n ⟨x,r,[],out⟩ y) :
    Contract (guarded next) (4*(x.length+1)+(2+(n+1)+1+1)) ⟨x,r,[],out⟩ y := by
  have guard:=native_check x r out
  rw [good] at guard
  exact guard.seq (choose_true flag _ (fromStacks (discard false)) (by rfl) ((discard_ok true x r out).seq cont))

theorem reject_decision (i : MachineModel.GraphCode) (a : ClassesEncoding.Input) (next : Routine)
    (x r : Word) (h : (FaceWire.decode x).val=none) :
    Contract (guarded next) (4*(x.length+1)+4) ⟨x,r,[],[]⟩
      ⟨x,r,[],[RandomizedBridge.verifyWord i a x]⟩ := by
  rw [RandomizedBridge.invalid_reply i a x h]
  exact reject next x r [] h

end MostLikelyDelaunay.CoinsReply
