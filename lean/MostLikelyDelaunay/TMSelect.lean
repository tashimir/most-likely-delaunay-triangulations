-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.TMBranch
import MostLikelyDelaunay.TMVector

namespace MostLikelyDelaunay.TMSelect
open WordMachine TMTable TMCall TMBranch TMRegisters
open TMRegisterScan TMVector StackTape

def unitCode (op : Op) (e : Cell) : Stacks.Code 1 :=
  fun (q,_,_,_)=>if q=0 then some ⟨1,.keep,.keep,op,e⟩ else none

def changeW (op : Op) (e : Cell) := fromStacks (unitCode op e)

def emitRev (e : Cell) (o : Word) : Word := match e with | none=>o | some b=>b::o

theorem changeW_ok (op : Op) (e : Cell) (x r w o : Word) : Contract (changeW op e) 2
    ⟨x,r,w,o⟩ ⟨x,r,op.apply w,emitRev e o⟩ := by
  apply of_steps (unitCode op e) _ _ (i:=1) (n:=1)
  · exact .more (i:=⟨1,.keep,.keep,op,e⟩) rfl (.done _)
  · rfl

def bitTest (h : Heads) := h.2.2==some true
def readBit (a b : Routine) := choose bitTest (seq (changeW .pop none) b) (seq (changeW .pop none) a)

theorem readBit_ok (a b : Routine) (v : Bool) {x r w o y n}
    (h : Contract (if v then b else a) n ⟨x,r,w,o⟩ y) :
    Contract (readBit a b) (n+4) ⟨x,r,v::w,o⟩ y := by
  cases v with
  | false=>
    have z:=(changeW_ok .pop none x r (false::w) o).seq h
    have all:=choose_false bitTest (seq (changeW .pop none) b) (seq (changeW .pop none) a) (show bitTest (readData ⟨x,r,false::w,o⟩)=false by rfl) z
    exact (show 2+(n+1)+1=n+4 by omega) ▸ all
  | true=>
    have z:=(changeW_ok .pop none x r (true::w) o).seq h
    have all:=choose_true bitTest (seq (changeW .pop none) b) (seq (changeW .pop none) a) (show bitTest (readData ⟨x,r,true::w,o⟩)=true by rfl) z
    exact (show 2+(n+1)+1=n+4 by omega) ▸ all

def cellBits : Cell→Word
  | none=>[false]
  | some b=>[true,b]

def readCell (f : Cell→Routine) := readBit (f none) (readBit (f (some false)) (f (some true)))

theorem readCell_ok (f : Cell→Routine) (c : Cell) {x r w o y n}
    (h : Contract (f c) n ⟨x,r,w,o⟩ y) :
    ∃ m≤n+8,Contract (readCell f) m ⟨x,r,cellBits c++w,o⟩ y := by
  cases c with
  | none=>
    exact ⟨n+4,by omega,readBit_ok _ _ false h⟩
  | some b=>
    have hh : Contract (if b then f (some true) else f (some false)) n ⟨x,r,w,o⟩ y := by
      cases b <;> exact h
    exact ⟨n+4+4,by omega,readBit_ok _ _ true (readBit_ok _ _ b hh)⟩

def readMany : ℕ→(List Cell→Routine)→Routine
  | 0,f=>f []
  | j+1,f=>readCell (fun c=>readMany j (fun cs=>f (c::cs)))

private theorem header_cons (v : Word) (vs : List Word) (w : Word) :
    header (v::vs) w=cellBits (top v)++header vs w := by cases v <;> rfl

theorem readMany_ok (vs : List Word) (f : List Cell→Routine) {x r w o y n}
    (h : Contract (f (vs.map top)) n ⟨x,r,w,o⟩ y) :
    ∃ m≤n+8*vs.length,Contract (readMany vs.length f) m ⟨x,r,header vs w,o⟩ y := by
  induction vs generalizing f with
  | nil=>exact ⟨n,by simp,h⟩
  | cons v vs ih=>
    obtain ⟨l,hl,p⟩:=ih (fun cs=>f (top v::cs)) h
    obtain ⟨m,hm,q⟩:=readCell_ok (fun c=>readMany vs.length (fun cs=>f (c::cs))) (top v) p
    refine ⟨m,by rw [List.length_cons,Nat.mul_succ];omega,?_⟩
    rw [header_cons]
    exact q

def stateWord (q : ℕ) : Word := List.replicate q true++[false]

def byState : ℕ→(ℕ→Routine)→Routine
  | 0,f=>seq (changeW .pop none) (f 0)
  | s+1,f=>readBit (f 0) (byState s (fun q=>f (q+1)))

theorem byState_ok (s q : ℕ) (f : ℕ→Routine) {x r w o y n}
    (le : q≤s) (run : Contract (f q) n ⟨x,r,w,o⟩ y) :
    ∃ m≤n+4*(s+1),Contract (byState s f) m ⟨x,r,stateWord q++w,o⟩ y := by
  induction s generalizing q f with
  | zero=>
    have zz:q=0:=by omega
    subst q
    exact ⟨2+(n+1),by omega,(changeW_ok .pop none x r (false::w) o).seq run⟩
  | succ s ih=>
    cases q with
    | zero=>exact ⟨n+4,by omega,readBit_ok _ _ false run⟩
    | succ q=>
      obtain ⟨l,hl,p⟩:=ih q (fun z=>f (z+1)) (by omega) run
      exact ⟨l+4,by omega,readBit_ok _ _ true p⟩

def prepend : Word→Routine
  | []=>skip
  | b::bs=>seq (prepend bs) (changeW (.push b) none)

theorem prepend_ok (v x r w o : Word) :
    Contract (prepend v) (3*v.length) ⟨x,r,w,o⟩ ⟨x,r,v++w,o⟩ := by
  induction v with
  | nil=>exact skip_ok _
  | cons b bs ih=>
    have p:=ih.seq (changeW_ok (.push b) none x r (bs++w) o)
    exact (show 3*bs.length+(2+1)=3*(b::bs).length by rw [List.length_cons];omega) ▸ p

end MostLikelyDelaunay.TMSelect
