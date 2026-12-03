-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.DeterministicWords
import MostLikelyDelaunay.DeterministicIteration

namespace MostLikelyDelaunay.DeterministicCore
open WordMachine LayoutCode LayoutLists Planar SampleSize
open DeterministicWords Sites

abbrev State := (List Site × ℕ) × ℕ × List Word
abbrev Data := List Site × ℚ

def depth {s : ℕ} (ε : ℚ) := SeedDim s * indexBits (s+1) ε

def initState : Op Data State :=
  let n:=fst.comp LayoutCode.length
  let k:=(n.pair snd).comp SamplingBudget.index
  let d:=((n.add n).pair k).comp LatticeNormalize.mulU
  (fst.pair k).pair (d.pair (konst ([[]] : List Word)))

def startState {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) (j : ℕ) : State :=
  ((sites c v,indexBits (s+1) ε),depth (s:=s) ε-j,words j)

theorem init_val {s : ℕ} (c : Centres s) (v : Columns s) {ε : ℚ} (he : 0<ε) :
    initState.val (sites c v,ε)=startState c v ε 0 := by
  let n:=(sites c v).length
  change ((sites c v,SamplingBudget.index.val (n,ε)),(n+n)*SamplingBudget.index.val (n,ε),[[]])=_
  rw [show n=s+1 from List.length_ofFn,SamplingBudget.index_val _ he]
  unfold startState depth
  rw [show SeedDim s=(s+1)+(s+1) by unfold SeedDim;omega]
  rfl

def loopCount : Op State ℕ := snd.L.add (konst 1)

def grow : Op State State :=
  let more (b : Bool) := snd.R.comp (OpMap (((konst b).pair var).comp cons))
  let ws:=((more false).pair (more true)).comp app
  let left:=(snd.L.pair (konst 1)).comp sub
  fst.pair (left.pair ws)

theorem grow_val {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) (j : ℕ) :
    grow.val (startState c v ε j)=startState c v ε (j+1) := by
  change ((sites c v,indexBits (s+1) ε),(depth (s:=s) ε-j)-1,expand (words j))=_
  rw [Nat.sub_sub]
  rfl

def finish : Op State Trial.Key :=
  let n:=fst.L.comp LayoutCode.length
  let q:=((fst.R.comp BinarySearch.power).pair (snd.R.comp LayoutCode.length)).comp SamplingBudget.bounded
  let trials:=((fst.L.pair (fst.R.pair q)).pair snd.R).comp Trial.trial.mapE
  ((n.comp FaceFallback.backup).pair trials).comp Histogram.faces

private theorem finish_state (ps : List Site) (k r : ℕ) (xs : List Word) :
    finish.val ((ps,k),r,xs)=Histogram.faces.val (FaceFallback.backup.val ps.length,
      xs.map (fun w=>Trial.trial.val ((ps,k,
        SamplingBudget.bounded.val (⟨2^k⟩,xs.length)),w))) := by
  simp only [finish,Op.comp,Op.L,Op.R,Op.pair,Op.mapE,BinarySearch.power,
    LayoutCode.length,fst,snd]

set_option maxHeartbeats 1600000 in
private theorem mapped_keys {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) :
    (words (depth (s:=s) ε)).map (fun w=>Trial.trial.val
      ((sites c v,indexBits (s+1) ε,bins (s+1) ε),w))=
      (results c v ε).map (Option.map (Faces.code (s+1))) := by
  let d:=depth (s:=s) ε
  simp only [results,List.map_map]
  apply List.map_congr_left
  intro w hw
  have l:=(mem_words w d).mp hw
  have h:=Trial.trial_val c v ε (readTape d w)
  let F:=fun z:Word=>Trial.trial.val
    ((sites c v,indexBits (s+1) ε,bins (s+1) ε),z)
  change F w=(rounded c v ε (readTape d w)).map (Faces.code (s+1))
  change F (List.ofFn (readTape d w))=_ at h
  exact (congrArg F (ofFn_read l).symm).trans h

theorem finish_val {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) :
    finish.val (startState c v ε (depth (s:=s) ε))=Faces.code (s+1) (winner c v ε) := by
  let k:=indexBits (s+1) ε
  let d:=depth (s:=s) ε
  let ps:=sites c v
  let xs:=words d
  have cap : 2^k≤xs.length := by
    rw [show xs.length=2^d from length d]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.le_mul_of_pos_left k (by unfold SeedDim;omega)
  unfold startState
  rw [finish_state,SamplingBudget.bounded_val,Nat.min_eq_right cap,show ps.length=s+1 from List.length_ofFn,
    FaceFallback.backup_eq,Histogram.faces_val]
  rw [show 2^k=bins (s+1) ε from rfl,mapped_keys c v ε]
  unfold winner
  apply Histogram.validMode_map _ Fallback.Valid
  · exact fun _ ha _ hb h=>Faces.code_inj ha hb h
  · rw [backup_eq];exact Fallback.valid_fallback _
  · exact valid_row c v ε

def doneCheck : Op State Bool := (snd.L.pair (konst 0)).comp le
def step : Machine := CompileSelect.choose doneCheck.tm finish.tm grow.tm

theorem step_more {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) {j : ℕ} (lt : j<depth (s:=s) ε) :
    (execute step (enc (startState c v ε j)) []).val=enc (startState c v ε (j+1)) := by
  have test:=doneCheck.run (startState c v ε j)
  change _=CompileUnary.flag (decide (depth (s:=s) ε-j≤0)) at test
  rw [show decide (depth (s:=s) ε-j≤0)=false by simp;omega] at test
  rw [step,CompileSelect.selected _ _ _ _ false test]
  exact (grow.run _).trans (congrArg enc (grow_val c v ε j))

theorem step_final {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) :
    (execute step (enc (startState c v ε (depth (s:=s) ε))) []).val=
    enc (Faces.code (s+1) (winner c v ε)) := by
  have test:=doneCheck.run (startState c v ε (depth (s:=s) ε))
  change _=CompileUnary.flag (decide (depth (s:=s) ε-depth (s:=s) ε≤0)) at test
  rw [Nat.sub_self] at test
  rw [step,CompileSelect.selected _ _ _ _ true test]
  exact (finish.run _).trans (congrArg enc (finish_val c v ε))

end MostLikelyDelaunay.DeterministicCore
