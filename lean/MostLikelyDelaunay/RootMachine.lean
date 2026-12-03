-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.RootTrial

namespace MostLikelyDelaunay.RootMachine
open WordMachine Registers TMTable CoinsFuel CoinsPoly FaceCost
open RegisterLink StackTape
open TMLink (left right states)
open RootTrial (compare)

def root (p : ℕ) (hp : 0<p) (n : ℕ) : ℕ :=
  Nat.find (show ∃ j, n≤j^p from ⟨n,Nat.le_self_pow hp.ne' n⟩)

theorem root_spec (p : ℕ) (hp : 0<p) (n : ℕ) :
    n≤(root p hp n)^p ∧ ∀ j<root p hp n, j^p<n := by
  let ex : ∃ j, n≤j^p := ⟨n,Nat.le_self_pow hp.ne' n⟩
  exact ⟨Nat.find_spec ex,fun _ hj=>Nat.lt_of_not_ge (Nat.find_min ex hj)⟩

theorem root_le (p : ℕ) (hp : 0<p) (n : ℕ) : root p hp n≤n :=
  Nat.find_min' _ (Nat.le_self_pow hp.ne' n)

theorem root_le_iff (p : ℕ) (hp : 0<p) (n j : ℕ) :
    root p hp n≤j ↔ n≤j^p := by
  have h:=root_spec p hp n
  exact ⟨fun le=>h.1.trans (Nat.pow_le_pow_left le p),fun pass=>by
    by_contra! short
    exact (Nat.not_lt_of_ge pass) (h.2 j short)⟩

private abbrev polynomial (p : ℕ) := powP .var p
private abbrev evalP (p : ℕ) := evaluator (polynomial p)
private abbrev trial (p : ℕ) := link (evalP p).program compare (fun _=>0)
private abbrev back (p : ℕ) := right (evalP p).s 3 2
private abbrev done (p : ℕ) := right (evalP p).s 3 3

private def recycle {s k} (g : Code s k) (again : State s) : Code s k := fun q h=>
  match g q h with
  | some i=>some i
  | none=>if q=again then some ⟨0,fun _=>.keep,none⟩ else none

private theorem original {s k} {g : Code s k} (again : State s) {n f z} (h : Steps g n f z) :
    Steps (recycle g again) n f z := by
  induction h with
  | done=>exact .done _
  | @more n f i z h _ ih=>
    apply Steps.more (i:=i) _ ih
    change (match action g f with | some i=>some i | none=>_)=some i
    rw [h]

private theorem back_edge {s k} {g : Code s k} {again : State s} (f : Frame s k)
    (atBack : f.state=again) (halt : action g f=none) :
    Steps (recycle g again) 1 f ⟨0,f.words,f.outRev⟩ := by
  apply Steps.more (i:=⟨0,fun _=>.keep,none⟩)
  · change (match action g f with | some i=>some i | none=>_)=_
    simp [halt,atBack]
  · exact .done _

private theorem stays_halted {s k} {g : Code s k} {again : State s} {f : Frame s k}
    (stop : action g f=none) (hd : f.state≠again) : action (recycle g again) f=none := by
  unfold action at *
  simp only [recycle,stop,ite_eq_right hd]

private def loop (p : ℕ) := recycle (trial p) (back p)
private abbrev entry (p j n : ℕ) := image (0 : State (states (evalP p).s 3)) (clean (unary j) (unary n) 0) []
private abbrev exitF (p j n : ℕ) := renameFrame (right (evalP p).s 3)
  (RootTrial.state 3 0 0 n (j^p-n) j)

private theorem eval_at (p j n : ℕ) : ∃ t q, t+j+j^p≤(evalP p).cap.atN j ∧
    Steps (evalP p).program t (image 0 (clean (unary j) (unary n) 0) [])
      (image q (clean (unary j) (unary n) (j^p)) []) ∧
    action (evalP p).program (image q (clean (unary j) (unary n) (j^p)) [])=none := by
  simpa only [unary,List.length_replicate,polynomial,powP_at,P.atN] using
    evaluate (polynomial p) (unary j) (unary n) []

private theorem miss (p j n : ℕ) (h : j^p<n) : ∃ t≤(evalP p).cap.atN j+2*n+4,
    Steps (loop p) t (entry p j n) (entry p (j+1) n) := by
  obtain ⟨a,c,ha,r,z⟩:=eval_at p j n
  have compareRun:=RootTrial.retry j n _ h
  have pass:=sequence (evalP p).program compare (fun _=>0) r z compareRun
  have stop:=finish (evalP p).program compare (fun _=>0) _
    (show action compare (RootTrial.state 2 (j+1) n 0 0 0)=none by rfl)
  have jump:=back_edge _ (again:=back p) rfl stop
  have path:=append _ (original (back p) pass) jump
  exact ⟨_,by omega,path⟩

private theorem hit (p j n : ℕ) (h : n≤j^p) : ∃ t≤(evalP p).cap.atN j+n+j+2,
    Steps (loop p) t (entry p j n) (exitF p j n) ∧ action (loop p) (exitF p j n)=none := by
  obtain ⟨a,c,ha,r,z⟩:=eval_at p j n
  have compareRun:=RootTrial.success j n _ h
  have pass:=sequence (evalP p).program compare (fun _=>0) r z compareRun
  have stop:=finish (evalP p).program compare (fun _=>0) _
    (show action compare (RootTrial.state 3 0 0 n (j^p-n) j)=none by rfl)
  have hd : done p≠back p := by
    intro eq
    have v:=congrArg Fin.val eq
    change (evalP p).s+1+3=(evalP p).s+1+2 at v
    omega
  refine ⟨_,by omega,original (back p) pass,?_⟩
  exact stays_halted stop hd

private def per (p : ℕ) : P := .plus (evalP p).cap (.plus (.times (.k 2) .var) (.k 4))
private theorem search (p n : ℕ) (hp : 0<p) (k j : ℕ) (remain : j+k=root p hp n) :
    ∃ t≤(k+1)*(per p).atN n, Steps (loop p) t (entry p j n) (exitF p (root p hp n) n) ∧
      action (loop p) (exitF p (root p hp n) n)=none := by
  have spec:=root_spec p hp n
  have bound:=root_le p hp n
  have mono:=(evalP p).cap.monotone (show j≤n by omega)
  induction k generalizing j with
  | zero=>
    simp only [Nat.add_zero] at remain
    subst j
    obtain ⟨t,ht,path,quit⟩:=hit p _ n spec.1
    exact ⟨t,by simp only [per,P.atN];omega,path,quit⟩
  | succ k ih=>
    obtain ⟨a,ha,one⟩:=miss p j n (spec.2 j (by omega))
    obtain ⟨b,hb,others,done⟩:=ih (j+1) (by omega) ((evalP p).cap.monotone (by omega))
    refine ⟨_,?_,append _ one others,done⟩
    rw [Nat.succ_mul]
    simp only [per,P.atN] at *; omega

private def code (p : ℕ) := link RootTrial.init (loop p) (fun _=>0)
private def time (p : ℕ) : P := .plus (.plus .var (.k 2)) (.times (.plus .var (.k 1)) (per p))
def machine (p : ℕ) := Driver.machine (k:=11) (code p) (time p)

theorem exact_root (p : ℕ) (hp : 0<p) (x r : Word) :
    (execute (machine p) x r).val=unary (root p hp x.length) := by
  apply Driver.execute_program (code p) (time p) (fun a _ => unary (root p hp a.length))
  intro a b
  have first:=RootTrial.start a b
  let m:=root p hp a.length
  obtain ⟨t,ht,path,halt⟩:=search p a.length hp m 0 (by simp [m])
  have total:=sequence RootTrial.init (loop p) (fun _=>0) first.1 first.2 path
  have stop:=finish RootTrial.init (loop p) (fun _=>0) _ halt
  have poly := Nat.mul_le_mul (Nat.add_le_add_right (root_le p hp a.length) 1)
    ((per p).monotone (Nat.le_add_right a.length b.length))
  refine ⟨b.length+1+a.length+t+1,_,?_,?_,stop,?_⟩
  · change b.length+1+a.length+t+1≤(a.length+b.length+2)+(a.length+b.length+1)*(per p).atN (a.length+b.length)
    have size:= Nat.mul_le_mul_right ((per p).atN (a.length+b.length)) (show a.length+1≤a.length+b.length+1 by omega)
    dsimp only [m] at ht;omega
  · rw [CoinsPoly.input_eq]
    exact total
  · change (unary (root p hp a.length)).reverse=unary _
    simp [unary]

end MostLikelyDelaunay.RootMachine
