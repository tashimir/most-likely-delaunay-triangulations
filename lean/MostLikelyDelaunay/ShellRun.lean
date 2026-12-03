-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ShellStep
import MostLikelyDelaunay.ShellBounds
import MostLikelyDelaunay.LayoutRanks

namespace MostLikelyDelaunay.ShellRun
open ShellCode Shell LayoutCode WordMachine GridDiskPeel GridDiskStars GridContourPeeling
open CompileUnary (tally)
open CompileLists (pack)
open Fold (thenDo call invoke)

private def T (xs : List ℕ) (R : ℕ→List ℕ) : Table:=xs.map (fun v=>(v,R v))

private theorem lookup (xs : List ℕ) (R : ℕ→List ℕ) (v : ℕ) (hv:v∈xs) : ((T xs R).lookup v).getD []=R v := by
  induction xs with
  | nil=>simp at hv
  | cons x xs ih=>
    by_cases e:v=x
    · subst v;simp [T]
    · have bit : (v==x)=false:=beq_eq_false_iff_ne.mpr e
      simpa [T,List.lookup_cons,bit] using ih ((List.mem_cons.mp hv).resolve_left e)

private def Invariant (d : ℕ×ℕ) (R : ℕ→List ℕ) (xs : List ℕ) (s : S) :=
  ∃ live outer acc M,s=st d (T xs R) live outer acc ∧ Disk d.1 d.2 R live outer M ∧
    live.length+acc.length=xs.length ∧ (∀ v∈live,v∈xs) ∧ (∀ t∈acc,t.1∈xs ∧ t.2.1∈xs ∧ t.2.2∈xs)

private theorem invariant_step (good : Invariant d R xs s) : Invariant d R xs (advance s) := by
  obtain ⟨live,o,acc,M,rfl,D,cnt,sub,arms⟩:=good
  by_cases ends:o=[d.1,d.2]
  · subst o;rw [end_step];exact ⟨_,_,_,_,rfl,D,cnt,sub,arms⟩
  · obtain ⟨f,mid,N,hit,_,after,c,l,r⟩:=removal D (fun v h=>lookup xs R v (sub v h)) ends
    refine ⟨_,_,_,N,chosen _ _ _ _ _ hit,after,?_,fun v hv=>sub v (List.mem_of_mem_erase hv),?_⟩
    · rw [List.length_erase_of_mem c,List.length_cons];have pos:=List.length_pos_of_mem c;omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|old
      · exact ⟨sub _ c,sub _ l,sub _ r⟩
      · exact arms _ old

def word (d : ℕ×ℕ) (xs : List ℕ) (R : ℕ→List ℕ) (tip : ℕ) :=
  enc ((d,xs,T xs R,tip) : Input)
private def fuel : Op Input ℕ:=var.R.L.comp length
private def result : Op S (List Triple):=var.R.R
def machine:=thenDo (call initial.tm fuel.tm (Iterate.machine ShellStep.op.tm ShellBounds.width)) result.tm

theorem peeled (d : ℕ×ℕ) (active : List ℕ) (adj : ℕ→List ℕ) (tip : ℕ)
    (out : Certified d.1 d.2 [d.1,tip,d.2]) {M : Mesh ℕ} (D : Disk d.1 d.2 adj active [d.1,tip,d.2] M)
    (hp : peel d.1 d.2 adj active.length active [d.1,tip,d.2]=some out) :
    (execute machine (word d active adj tip) []).val=pack LayoutRanks.instr out.steps := by
  let seed:=st d (T active adj) active [d.1,tip,d.2] []
  have ok (k : ℕ) : Invariant d adj active (iter seed k) := by
    induction k with
    | zero=>exact ⟨_,_,[],M,rfl,D,by simp,fun _ h=>h,by simp⟩
    | succ k ih=>exact invariant_step ih
  have cost (k : ℕ) : (enc (iter seed k)).length≤ShellBounds.width.atN ((enc seed).length+(tally active.length).length) := by
    obtain ⟨live,o,acc,M',eq,disk,cnt,sub,arms⟩:=ok k
    rw [eq]
    have lo:=List.Subperm.length_le (disk.contourSimple.subperm disk.included)
    exact ShellBounds.bound d _ active live o tip acc (by omega) (by omega) (by omega) sub
      (fun v h=>sub v (disk.included v h)) arms
  have run:=Iterate.trace ShellStep.op.tm ShellBounds.width (enc seed) (tally active.length)
    (fun i=>enc (iter seed i)) rfl (fun i _=>by rw [ShellStep.op.run,ShellStep.value];rfl) (fun i _=>cost i)
  have sol:=operational active.length D (lookup active adj) [] (GridPeelTape.projects _ _ _ _ _ _ hp)
  have found : (iter seed active.length).2.2=out.steps.map triple:=by simpa [seed] using sol
  change (execute machine (enc ((d,active,T active adj,tip):Input)) []).val=_
  rw [machine,thenDo,Compose.exact_result,invoke,initial.run,fuel.run]
  change (execute result.tm (execute _ (enc seed) (tally active.length)).val []).val=_
  rw [run,show (tally active.length).length=active.length from List.length_replicate,result.run]
  change pack enc (iter seed active.length).2.2=_
  rw [found]
  simp only [pack,List.flatMap_map,Function.comp_def]
  rfl

end MostLikelyDelaunay.ShellRun
