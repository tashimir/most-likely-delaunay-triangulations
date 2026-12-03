-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.TrialTable
import MostLikelyDelaunay.CoinAllowance
import MostLikelyDelaunay.MachineModel

namespace MostLikelyDelaunay.FiniteReader
open Classes FairCoins TrialTable WordKernel ClassesNative FaceCost

def branch (coin : Bool) (done : Word→Tree) : ℕ→Word→Tree
  | 0,acc=>done acc.reverse
  | k+1,acc=>.read coin (done acc.reverse) (branch coin done k (false::acc)) (branch coin done k (true::acc))

theorem walk_x (f : Word→Tree) (k : ℕ) (acc x r : Word) :
    walk (branch false f k acc) x r=walk (f (acc.reverse++x.take k)) (x.drop k) r := by
  induction k generalizing acc x with
  | zero=>simp [branch]
  | succ k ih=>
    cases x with
    | nil=>simp [branch,walk]
    | cons b bs=>cases b <;> simp [branch,walk,ih,List.append_assoc]

theorem walk_r (f : Word→Tree) (k : ℕ) (acc x r : Word) :
    walk (branch true f k acc) x r=walk (f (acc.reverse++r.take k)) x (r.drop k) := by
  induction k generalizing acc r with
  | zero=>simp [branch]
  | succ k ih=>
    cases r with
    | nil=>simp [branch,walk]
    | cons b bs=>cases b <;> simp [branch,walk,ih,List.append_assoc]

def tree (p : Kernel Word List.length) (L B : ℕ) : Tree :=
  branch false (fun x=>branch true (fun r=>.result (CoinAllowance.usePrefix p x r)) B []) L []

def native (p : Kernel Word List.length) (L B : ℕ) : WordCode :=
  ⟨machine (tree p L B),.k B⟩

theorem executes (p : Kernel Word List.length) (L B : ℕ) (x r : Word) :
    (WordMachine.execute (native p L B).machine x r).val=
    [CoinAllowance.usePrefix p (x.take L) (r.take B)] := by
  rw [native,execute_tree]
  simp only [tree,walk_x,walk_r,List.reverse_nil,List.nil_append,walk]

def truncate (L : ℕ) : Transform Word List.length Word List.length where
  run x:=⟨x.take L,2*x.length+2⟩
  bound:=⟨.plus (.times (.k 3) .var) (.k 2),fun x=>by
    change (x.take L).length+(2*x.length+2)≤3*x.length+2
    simp only [List.length_take];omega⟩

theorem prefix_run (p : Kernel Word List.length) (L : ℕ) (x r : Word) :
    CoinAllowance.usePrefix (p.pullback (truncate L)) x r=CoinAllowance.usePrefix p (x.take L) r := by
  rfl

theorem truncate_trials (p : Kernel Word List.length) (L : ℕ) (b : P)
    (cap : ∀ x,p.bits x≤b.atN x.length) :
    SameTrials (p.pullback (truncate L)) (wordKernel (native p L (b.atN L))) := by
  apply CoinAllowance.same_trials
  · intro x
    exact (cap (x.take L)).trans (b.monotone (by simp))
  · intro x r len
    rw [executes]
    change CoinAllowance.usePrefix p (x.take L) (r.take (b.atN L))=_
    rw [show r.take (b.atN L)=r by apply List.take_of_length_le;exact le_of_eq len]
    rfl

def graphTrial (f : MachineModel.MapCode) (i : MachineModel.GraphCode) :=
  (MachineModel.basis.graph i).pullback (MachineModel.basis.toGraph f)

theorem bounded_input (f : MachineModel.MapCode) (i : MachineModel.GraphCode) (L : ℕ) :
    ∃ q : WordCode,∀ x,x.length≤L → ∀ bit,
    count (fun t=>(graphTrial f i).accept x t=bit)*2^((wordKernel q).bits x) =
    count (fun t=>(wordKernel q).accept x t=bit)*2^((graphTrial f i).bits x) := by
  let p:=graphTrial f i
  obtain ⟨b,cap⟩:=CoinAllowance.coin_majorant p
  refine ⟨native p L (b.atN L),fun x short bit=>?_⟩
  have eq:=truncate_trials p L b cap x bit
  change count (fun t=>p.accept (x.take L) t=bit)*_=_*2^(p.bits (x.take L)) at eq
  rwa [List.take_of_length_le short] at eq

theorem prefix_source (f : MachineModel.MapCode) (i : MachineModel.GraphCode) (L : ℕ)
    (stable : ∀ x,((MachineModel.basis.toGraph f).run (x.take L)).val=
      ((MachineModel.basis.toGraph f).run x).val) :
    ∃ q : WordCode,SameTrials (graphTrial f i) (wordKernel q) := by
  let p:=graphTrial f i
  obtain ⟨b,cap⟩:=CoinAllowance.coin_majorant p
  refine ⟨native p L (b.atN L),fun x bit=>?_⟩
  let g:=MachineModel.basis.graph i
  let v:=fun y=>((MachineModel.basis.toGraph f).run y).val
  have eq:=truncate_trials p L b cap x bit
  change count (fun t=>g.accept (v (x.take L)) t=bit)*_=_*2^(g.bits (v (x.take L))) at eq
  have hx : v (x.take L)=v x:=stable x
  rw [hx] at eq
  exact eq

end MostLikelyDelaunay.FiniteReader
