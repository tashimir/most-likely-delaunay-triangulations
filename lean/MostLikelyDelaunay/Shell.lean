-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ShellCode

namespace MostLikelyDelaunay.Shell
open GridDiskPeel GridDiskFan GridContourPeeling GridDiskStars ShellCode

def query (T : Table) (active outer : List ℕ) :=
  scan (fun v=>((T.lookup v).getD []).filter (fun w=>decide (w∈active))) outer

def advance (s : S) : S :=
  let ⟨⟨d,T⟩,⟨xs,o⟩,acc⟩:=s
  match query T xs o with
  | none=>s
  | some (f,mid)=>st d T (xs.erase f.centre) (cut f mid).new ((f.centre,f.left,f.right)::acc)

def iter (s : S) : ℕ→S
  | 0=>s
  | k+1=>advance (iter s k)

theorem front (s : S) (k : ℕ) : iter s (k+1)=iter (advance s) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact congrArg advance ih

theorem end_step (d : ℕ×ℕ) (T : Table) (xs : List ℕ) (acc : List Triple) :
    advance (st d T xs [d.1,d.2] acc)=st d T xs [d.1,d.2] acc := rfl

theorem end_iter (d : ℕ×ℕ) (T : Table) (xs : List ℕ) (acc : List Triple) (k : ℕ) :
    iter (st d T xs [d.1,d.2] acc) k=st d T xs [d.1,d.2] acc := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iter,ih,end_step]

private theorem agree {α β : Type} (xs : List α) (f g : α→Option β) (eq : ∀ x∈xs,f x=g x) :
    xs.findSome? f=xs.findSome? g := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.findSome?_cons,eq x List.mem_cons_self,ih (fun y hy=>eq y (.tail _ hy))]

theorem removal {d : ℕ×ℕ} {T : Table} {R : ℕ→List ℕ} {xs o : List ℕ} {M : Mesh ℕ}
    (D : Disk d.1 d.2 R xs o M) (faith : ∀ v∈xs,(T.lookup v).getD []=R v) (ne : o≠[d.1,d.2]) :
    ∃ f mid N, query T xs o=some (f,mid) ∧
      scan (fun v=>(R v).filter (fun w=>decide (w∈xs))) o=some (f,mid) ∧
      Disk d.1 d.2 R (xs.erase f.centre) (cut f mid).new N ∧ f.centre∈xs ∧ f.left∈xs ∧ f.right∈xs := by
  obtain ⟨f,mid,chosen⟩:=scan_total D (disk_noncrossing d.1 d.2 R) ne
  obtain ⟨mem,valid⟩:=scan_selected chosen
  have form : f.outline=o:=by simpa using frames_sound [] o mem
  have old : (cut f mid).old=o:=(before_eq ..).trans form
  obtain ⟨N,after,_⟩:=successor (old.symm ▸ D) (selected_fan D form valid)
  have real:=(scan_ungated D).trans chosen
  have eq : query T xs o=scan (fun v=>(R v).filter (fun w=>decide (w∈xs))) o := by
    apply agree
    intro s hs
    dsimp only
    rw [faith s.centre (frame_present_active D hs)]
  refine ⟨f,mid,N,eq.trans real,real,after,frame_present_active D mem,?_,?_⟩
  all_goals apply D.included;rw [←form];simp [Frame.outline]

theorem chosen (d : ℕ×ℕ) (T : Table) (xs o : List ℕ) (acc : List Triple)
    {f : Frame ℕ} {mid : List ℕ} (found : query T xs o=some (f,mid)) :
    advance (st d T xs o acc)=st d T (xs.erase f.centre) (cut f mid).new ((f.centre,f.left,f.right)::acc) := by
  simp only [advance,st,found]

theorem operational {d : ℕ×ℕ} {T : Table} {R : ℕ→List ℕ} (k : ℕ) {xs o : List ℕ} {M : Mesh ℕ}
    (D : Disk d.1 d.2 R xs o M) (faith : ∀ v∈xs,(T.lookup v).getD []=R v)
    (acc : List Triple) {ps : List (GridInsertion.Step ℕ)} (success : GridPeelTape.plan d.1 d.2 R k xs o=some ps) :
    (iter (st d T xs o acc) k).2.2=ps.reverse.map triple++acc := by
  induction k generalizing xs o M acc ps with
  | zero=>
    rw [GridPeelTape.plan] at success
    split at success
    · cases success;rfl
    · contradiction
  | succ k ih=>
    by_cases ends:o=[d.1,d.2]
    · subst o
      rw [end_iter]
      simp only [GridPeelTape.plan,ite_true,Option.some.injEq] at success
      subst ps;rfl
    · obtain ⟨f,mid,N,w,real,after,_,_,_⟩:=removal D faith ends
      rw [GridPeelTape.plan,ite_eq_right ends,real] at success
      dsimp only [Bind.bind,Option.bind] at success
      cases tail : GridPeelTape.plan d.1 d.2 R k (xs.erase f.centre) (cut f mid).new with
      | none=>simp [tail] at success
      | some ts=>
        simp [tail] at success
        subst ps
        rw [front,chosen _ _ _ _ _ w,ih after (fun v hv=>faith v (List.mem_of_mem_erase hv)) _ tail]
        simp [triple]

end MostLikelyDelaunay.Shell
