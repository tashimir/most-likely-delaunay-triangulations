-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.MachineModel
import MostLikelyDelaunay.ClassesNative

namespace MostLikelyDelaunay.CoinAllowance
open Classes ClassesNative WordKernel FairCoins PolynomialBounds FaceCost

def firstBits {m n : ℕ} (h : m≤n) (t : Tape n) : Tape m :=
  fun i=>t ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩

def split {m n : ℕ} (h : m≤n) : Tape n ≃ Tape m × Tape (n-m) where
  toFun t := (firstBits h t,fun i=>t ⟨m+i.val,by have:=i.isLt;omega⟩)
  invFun u i := if k : i.val<m then u.1 ⟨i.val,k⟩ else u.2 ⟨i.val-m,by have:=i.isLt;omega⟩
  left_inv t := by
    funext i
    dsimp only
    split_ifs with k
    · rfl
    · apply congrArg t
      apply Fin.ext
      dsimp
      omega
  right_inv u := by
    apply Prod.ext
    · funext i
      dsimp [firstBits]
      rw [dite_eq_left i.isLt]
    · funext i
      dsimp
      rw [dite_eq_right (by omega)]
      apply congrArg u.2
      apply Fin.ext
      dsimp
      omega

theorem firstBits_word {m n : ℕ} (h : m≤n) (t : Tape n) :
    List.ofFn (firstBits h t)=(List.ofFn t).take m := by
  apply List.ext_getElem
  · simp [h]
  · intro i h₁ h₂
    simp [firstBits]

def usePrefix (p : Kernel Word List.length) (x : Word) (r : Word) : Bool :=
  if h : p.bits x≤r.length then p.accept x (firstBits h (fun i=>r[i])) else false

theorem usePrefix_tape (p : Kernel Word List.length) (x : Word) {n : ℕ}
    (h : p.bits x≤n) (t : Tape n) :
    usePrefix p x (List.ofFn t)=p.accept x (firstBits h t) := by
  unfold usePrefix
  rw [dite_eq_left (by simpa only [List.length_ofFn] using h)]
  congr 1
  funext i
  simp [firstBits]

theorem same_trials (p : Kernel Word List.length) (q : WordCode)
    (enough : ∀ x,p.bits x≤q.clock.atN x.length)
    (simulate : ∀ x r,r.length=q.clock.atN x.length →
      (WordMachine.execute q.machine x r).val.headD false=usePrefix p x r) :
    SameTrials p (wordKernel q) := by
  apply same_trials_of_padding
  intro x
  refine ⟨_,split (enough x),?_⟩
  intro t
  change (WordMachine.execute q.machine x (List.ofFn t)).val.headD false=p.accept x (firstBits (enough x) t)
  exact (simulate x (List.ofFn t) (by rw [List.length_ofFn];rfl)).trans (usePrefix_tape p x (enough x) t)

def DeterministicRealization (p : Kernel Word List.length) : Prop :=
  ∃ q : WordCode, (∀ x,p.bits x≤q.clock.atN x.length) ∧
    ∀ x r,r.length=q.clock.atN x.length →
      (WordMachine.execute q.machine x r).val.headD false=usePrefix p x r

theorem compile_trial (p : Kernel Word List.length) (h : DeterministicRealization p) :
    ∃ q : WordCode,SameTrials p (wordKernel q) := by
  obtain ⟨q,enough,simulate⟩:=h
  exact ⟨q,same_trials p q enough simulate⟩

theorem coin_majorant (p : Kernel Word List.length) : ∃ b:P,∀ x,p.bits x≤b.atN x.length :=
  p.coinBound

theorem compile_basis {X : Type} {s : X→ℕ} (B : Basis X s)
    (deterministic : ∀ f i,DeterministicRealization ((B.graph i).pullback (B.toGraph f))) :
    Compilation B := fun f i=>compile_trial _ (deterministic f i)

end MostLikelyDelaunay.CoinAllowance
