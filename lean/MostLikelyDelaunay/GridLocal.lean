-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.LayoutCollar
import MostLikelyDelaunay.ShellRun
import MostLikelyDelaunay.CoordinateTable
import MostLikelyDelaunay.GridRecoveredPeelBits
import MostLikelyDelaunay.GridDiskLabelCoordinates

namespace MostLikelyDelaunay.GridLocal
open GridEdgeListProducer GridContourPeeling GridDiskPeel GridDiskStars GridInsertion BitGridInputRestore
open BuildCircuit WordMachine
open CompilePair (pairWord)
open CompileUnary (tally)
open LayoutCode (enc)

private def seed := (input.R.apply LayoutFaces.arcs.tm).L
private def collarData := (input.pair seed).apply LayoutCollar.machine
private def removals := (seed.pair collarData).apply ShellRun.machine
def machine := ((input.L.pair (seed.pair (collarData.L.pair removals))).apply CoordinateTable.machine).machine

theorem from_rotation (n : ℕ) (rs : Rotation) (d : Arc) (hd : (arcRows rs).head?=some d)
    (M : Mesh ℕ) (D : Disk d.1 d.2 (collar n rs d).2.1 (collar n rs d).1
      [d.1,(collar n rs d).2.2,d.2] M) :
    ∃ c, component n rs=some c ∧
      (execute machine (enc (n,rs)) []).val=PackedBase.table c := by
  let data:=collar n rs d
  obtain ⟨out,hp,perm,_⟩:=D.peels
  have ha : ∀ p∈out.steps,p.left∈data.1 ∧ p.right∈data.1 := by
    obtain ⟨legal,_,_,seen,_,_⟩:=shelling_correct D.poles out.sound
    intro p h
    have both:=GridDiskLabelTape.anchors_seen (State.init d.1 d.2) out.steps (State.base _ _ D.poles) legal p h
    exact ⟨perm.mem_iff.mp ((seen _).1 both.1),perm.mem_iff.mp ((seen _).1 both.2)⟩
  have hcap : 2+out.steps.length≤data.1.length := by
    have h:out.steps.length+2=data.1.length:=(GridRecoveredPeelBits.size_of_order out.sound).trans perm.length_eq
    omega
  refine ⟨fromRemovals n d data.1 out.steps,?_,?_⟩
  · unfold component
    rw [hd]
    change ((peel d.1 d.2 data.2.1 data.1.length data.1 [d.1,data.2.2,d.2]).bind
      (fun o=>some (fromRemovals n d data.1 o.steps)))=_
    rw [hp];rfl
  have fstval : input.L.val (enc (n,rs))=tally n := proj true _ _
  have sndval : input.R.val (enc (n,rs))=enc rs := proj false _ _
  have dart : seed.val (enc (n,rs))=enc d := by
    have ar : (input.R.apply LayoutFaces.arcs.tm).val (enc (n,rs))=enc (arcRows rs) := by
      rw [val_apply,sndval,LayoutFaces.arcs.run,LayoutFaces.arcs_value]
    rw [seed,Wire.L,val_side,ar]
    cases e:arcRows rs with
    | nil=>simp [e] at hd
    | cons a ds=>
      obtain rfl : a=d :=by simpa [e] using hd
      exact proj true _ _
  have c : collarData.val (enc (n,rs))=enc (data.1,data.1.map (fun v=>(v,data.2.1 v)),data.2.2) := by
    rw [collarData,val_apply,val_pair,val_input,dart]
    exact LayoutCollar.exact_collar n rs d
  have a : collarData.L.val (enc (n,rs))=enc data.1 := by rw [Wire.L,val_side,c];exact proj true _ _
  have rem : removals.val (enc (n,rs))=CompileLists.pack LayoutRanks.instr out.steps := by
    rw [removals,val_apply,val_pair,dart,c]
    exact ShellRun.peeled d data.1 data.2.1 data.2.2 out D hp
  rw [machine,Wire.correct,val_apply,val_pair,fstval,val_pair,dart,val_pair,a,rem]
  exact CoordinateTable.from_removals n d data.1 out.steps ha hcap

end MostLikelyDelaunay.GridLocal
