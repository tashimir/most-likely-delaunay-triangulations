-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.TMSelect
import MostLikelyDelaunay.Registers

namespace MostLikelyDelaunay.TMStep
open WordMachine TMTable TMCall TMBranch TMSelect
open TMRegisterScan TMVector StackTape Registers

def regs {s k} (f : Frame s k) := List.ofFn f.words
def regBits {s k} (f : Frame s k) := (bank (regs f)).length
def packed {s k} (f : Frame s k) : Data := ⟨bank (regs f),[],stateWord f.state.val,f.outRev⟩
def stopped {s k} (f : Frame s k) : Data := ⟨bank (regs f),[],[],f.outRev⟩
def result {s k} (f : Frame s k) : Option (Instruction s k)→Data
  | none=>stopped f
  | some i=>packed (advance f i)

def onAction {s k} : Option (Instruction s k)→Routine
  | none=>skip
  | some i=>seq (executeOps 0 (List.ofFn i.ops))
    (seq (changeW .keep i.emit) (prepend (stateWord i.next.val)))

private theorem zip {s k} (f : Frame s k) (i : Instruction s k) :
    List.zipWith Op.apply (List.ofFn i.ops) (regs f)=regs (advance f i) := by
  apply List.ext_getElem <;> simp [regs,advance]

private theorem state_length (q : ℕ) : (stateWord q).length=q+1 := by simp [stateWord]

private theorem onAction_ok {s k} (f : Frame s k) (i : Option (Instruction s k)) (B : ℕ)
    (cap : regBits f+2*k≤B) : ∃ n≤k*(4*B+k+9)+3*(s+1)+4,
    Contract (onAction i) n (stopped f) (result f i) := by
  cases i with
  | none=>exact ⟨0,Nat.zero_le _,skip_ok _⟩
  | some i=>
    have L : (regs f).length=k:=List.length_ofFn
    obtain ⟨n,hn,h⟩:=executeOps_ok (List.ofFn i.ops) (regs f) [] [] f.outRev B k
      (List.length_ofFn.trans L.symm) (by simpa only [List.nil_append,L,regBits] using cap) (by simp [regs])
    simp only [List.nil_append,zip] at h
    let w:=bank (regs (advance f i))
    have endRun:=(changeW_ok .keep i.emit w [] [] f.outRev).seq
      (prepend_ok (stateWord i.next.val) w [] [] (emitRev i.emit f.outRev))
    have z:=h.seq endRun
    refine ⟨n+(2+(3*(stateWord i.next.val).length+1)+1),?_,?_⟩
    · rw [state_length];rw [L] at hn
      have:=i.next.isLt;omega
    · have out : emitRev i.emit f.outRev=(advance f i).outRev := by cases h:i.emit <;> simp [advance,emitRev,h]
      rw [out] at z
      change Contract _ _ ⟨bank (regs f),[],[],f.outRev⟩ ⟨w,[],stateWord i.next.val,(advance f i).outRev⟩
      simpa only [List.append_nil,List.length_nil,onAction] using z

def cellAt {k} (cs : List Cell) (i : Fin k) : Cell := cs[i.val]?.join

def selected {s k} (g : Code s k) (q : ℕ) (cs : List Cell) : Routine :=
  onAction (g ⟨q%(s+1),Nat.mod_lt _ (by omega)⟩ (cellAt cs))

private theorem actual {s k} (g : Code s k) (f : Frame s k) :
    selected g f.state.val ((regs f).map top)=onAction (action g f) := by
  have state : (⟨f.state.val%(s+1),Nat.mod_lt _ (by omega)⟩:State s)=f.state :=
    Fin.ext (Nat.mod_eq_of_lt f.state.isLt)
  have heads : cellAt ((regs f).map top)=(fun i:Fin k=>top (f.words i)) := by
    funext i
    simp [cellAt,regs,List.map_ofFn]
  simp only [selected,state,heads,action]

def body {s k} (g : Code s k) : Routine :=
  byState s (fun q=>seq (gather 0 k) (readMany k (selected g q)))

def work (s k B : ℕ) := 2*(k*(4*B+k+9))+8*k+7*(s+1)+10

theorem body_ok {s k} (g : Code s k) (f : Frame s k) (B : ℕ) (cap : regBits f+2*k≤B) :
    ∃ n≤work s k B,Contract (body g) n (packed f) (result f (action g f)) := by
  let vs:=regs f
  have L : vs.length=k:=List.length_ofFn
  obtain ⟨a,ha,u⟩:=onAction_ok f (action g f) B cap
  rw [←actual g f] at u
  obtain ⟨r,hr,read⟩:=readMany_ok vs (selected g f.state.val) u
  rw [L] at hr read
  obtain ⟨t,ht,collect⟩:=gather_ok vs [] [] f.outRev B k (by change regBits f≤B;omega)
    (by simp only [List.nil_append,L,Nat.le_refl])
  simp only [List.nil_append,List.length_nil,L] at collect ht
  have branch:=collect.seq read
  obtain ⟨n,hn,h⟩:=byState_ok s f.state.val (fun q=>seq (gather 0 k) (readMany k (selected g q)))
    (by have:=f.state.isLt;omega) branch
  refine ⟨n,?_,?_⟩
  · unfold work;omega
  · simpa only [body,packed,List.append_nil] using h

end MostLikelyDelaunay.TMStep
