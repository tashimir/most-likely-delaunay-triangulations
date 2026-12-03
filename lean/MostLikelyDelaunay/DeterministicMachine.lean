-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.FaceRun
import MostLikelyDelaunay.DeterministicCore
import MostLikelyDelaunay.DeterministicEntry

namespace MostLikelyDelaunay.DeterministicMachine
open WordMachine TMTable LayoutCode Planar SampleSize
open Sites (sites)
open DeterministicCore DeterministicWords

def preflight : Op (Bool × Data) ℕ := (snd.comp initState).comp (snd.L.add (konst 2))

def enter : Op (Bool × Data) (Bool × State) := (konst true).pair (snd.comp initState)
def more : Op (Bool × State) (Bool × State) := (konst true).pair (snd.comp grow)
def emit : Op (Bool × State) Trial.Key := snd.comp finish
def doneFlag : Op (Bool × State) Bool := snd.comp doneCheck
def stepper : Machine := CompileSelect.choose (Fold.side true)
  (CompileSelect.choose doneFlag.tm emit.tm more.tm) enter.tm
def routine :=DeterministicEntry.routine preflight.tm stepper

def input {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) := enc (false,sites c v,ε)
def work {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) (j : ℕ) :=
  enc (true,startState c v ε j)
def answer {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) :=
  enc (Faces.code (s+1) (winner c v ε))

private theorem tag [Rep α] (b : Bool) (a : α) :
    (execute (Fold.side true) (enc (b,a)) []).val=CompileUnary.flag b :=
  Fold.halves true (enc b) (enc a)

theorem count {s : ℕ} (c : Centres s) (v : Columns s) {ε : ℚ} (he : 0<ε) :
    (execute preflight.tm (input c v ε) []).val.length=depth (s:=s) ε+2 := by
  unfold input
  rw [preflight.run]
  change (enc ((initState.val (sites c v,ε)).2.1+2)).length=_
  rw [init_val c v he,SamplerLoop.len_nat]
  simp [startState]

private theorem enter_correct {s : ℕ} (c : Centres s) (v : Columns s) {ε : ℚ} (he : 0<ε) :
    (execute stepper (input c v ε) []).val=work c v ε 0 := by
  unfold input work stepper
  rw [CompileSelect.selected _ _ _ _ false (tag false _),enter.run]
  change enc (true,initState.val (sites c v,ε))=_
  rw [init_val c v he]

private theorem work_correct {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) {j : ℕ}
    (h : j<depth (s:=s) ε) : (execute stepper (work c v ε j) []).val=work c v ε (j+1) := by
  have t:=doneFlag.run (true,startState c v ε j)
  change _=CompileUnary.flag (decide (depth (s:=s) ε-j≤0)) at t
  rw [show decide (depth (s:=s) ε-j≤0)=false by simp;omega] at t
  unfold stepper work
  rw [CompileSelect.selected _ _ _ _ true (tag true _),CompileSelect.selected _ _ _ _ false t,more.run]
  change enc (true,grow.val (startState c v ε j))=_
  rw [grow_val]

private theorem emit_correct {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) :
    (execute stepper (work c v ε (depth (s:=s) ε)) []).val=answer c v ε := by
  have t:=doneFlag.run (true,startState c v ε (depth (s:=s) ε))
  change _=CompileUnary.flag (decide (depth (s:=s) ε-depth (s:=s) ε≤0)) at t
  rw [Nat.sub_self] at t
  unfold stepper work
  rw [CompileSelect.selected _ _ _ _ true (tag true _),CompileSelect.selected _ _ _ _ true t,emit.run]
  simp only [↓reduceIte,emit,Op.comp,snd]
  exact congrArg enc (finish_val c v ε)

private def trace {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) : ℕ→Word
 | 0=>input c v ε
 | j+1=>if j≤depth (s:=s) ε then work c v ε j else answer c v ε

private theorem advances {s : ℕ} (c : Centres s) (v : Columns s) {ε : ℚ} (he : 0<ε)
    (j : ℕ) (hj : j<depth (s:=s) ε+2) :
    (execute stepper (trace c v ε j) []).val=trace c v ε (j+1) := by
  cases j with
  | zero=>simpa [trace] using enter_correct c v he
  | succ j=>
    have le : j≤depth (s:=s) ε :=by omega
    simp only [trace,ite_eq_left le]
    by_cases h:j<depth (s:=s) ε
    · rw [ite_eq_left (show j+1≤_ by omega)]
      exact work_correct c v ε h
    · have e:j=depth (s:=s) ε :=by omega
      subst j
      rw [ite_eq_right (by omega)]
      exact emit_correct c v ε

private theorem word_size (w : Word) : (enc w).length≤3*w.length := by
  have h:=Histogram.list_size w 1 (fun b _ => by cases b <;> decide)
  simpa only [show 2*1+1=3 by decide,Nat.mul_comm] using h

private theorem words_size (j : ℕ) : (enc (words j)).length≤2^j*(6*j+1) := by
  have h:=Histogram.list_size (words j) (3*j) (fun b hb=>by
    simpa only [(mem_words b j).mp hb] using word_size b)
  rw [DeterministicWords.length] at h
  convert h using 1
  ring

private def width (L n k D : ℕ) :=
  4*L+2*k+2*D+2^D*(6*D+1)+Histogram.keyBound n+12

private theorem small {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) (i : ℕ) :
    (trace c v ε i).length≤width (input c v ε).length (s+1) (indexBits (s+1) ε) (depth (s:=s) ε) := by
  let D:=depth (s:=s) ε
  let k:=indexBits (s+1) ε
  let L:=(input c v ε).length
  have siteBound : (enc (sites c v)).length≤L := by
    dsimp only [L,input]
    rw [SamplerLoop.len_pair,SamplerLoop.len_pair]
    omega
  cases i with
  | zero=>
    change L≤width L (s+1) k D
    unfold width
    omega
  | succ j=>
    simp only [trace]
    by_cases h:j≤D
    · rw [ite_eq_left h]
      have listBound : (enc (words j)).length≤2^D*(6*D+1) :=
        (words_size j).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) (by omega))
      change (enc (true,((sites c v,k),D-j,words j))).length≤width L (s+1) k D
      simp only [SamplerLoop.len_pair,SamplerLoop.len_nat]
      have t:(enc true).length=1 :=rfl
      unfold width
      omega
    · rw [ite_eq_right h]
      exact (Faces.stored_size (winner c v ε)).trans (by unfold width;omega)

private theorem base_bound (L n k D : ℕ) (kD:k≤D) :
    L+(D+2)+width L n k D+2 ≤ 80*(L+n+2^D+1)^4 := by
  let b:=L+n+2^D+1
  have d0 : D≤2^D := Nat.lt_two_pow_self.le
  have hL:L≤b :=by dsimp [b];omega
  have hn:n≤b :=by dsimp [b];omega
  have hM:2^D≤b :=by dsimp [b];omega
  have hD:=d0.trans hM
  have hk:=kD.trans hD
  have one:1≤b :=by dsimp [b];omega
  have p1:b≤b^4 :=Nat.le_self_pow (by decide) _
  have p2:b^2≤b^4 :=Nat.pow_le_pow_right one (by decide)
  have p3:b^3≤b^4 :=Nat.pow_le_pow_right one (by decide)
  have lists : 2^D*(6*D+1)≤6*b^2+b := by
    calc _ ≤ b*(6*b+1) := Nat.mul_le_mul hM (by omega)
         _ = _ := by ring
  have keys : Histogram.keyBound n ≤ 10*b^4+5*b^3 := by
    calc _ ≤ b^3*(2*(5*b+2)+1) :=
           Nat.mul_le_mul (Nat.pow_le_pow_left hn 3) (by omega)
         _ = _ := by ring
  have pos:1≤b^4 :=one.trans p1
  change _≤80*b^4
  unfold width
  omega

theorem deterministic :
    ∃ C a : ℕ,∀ {s : ℕ} (c : Centres s) (v : Columns s) {ε : ℚ},
    0<ε → ε≤1 →
    let n:=s+1
    let q:=bins n ε
    let x:=input c v ε
    let p:=GaussianBins.probability (original c v)
    ∃ t : Reduction.Faces n, Fallback.Valid t ∧
      TypeMaximum.optimum p-(ε:ℝ)≤p t ∧ (q:ℚ)<8*(n:ℚ)^4/ε ∧
      ∃ steps last, steps≤C*(x.length+n+q^(2*n)+1)^a ∧
        Runs routine.control steps (start (compile routine.control 0) x []) last ∧
        routine.control (key last)=none ∧ last.outRev.reverse=enc (Faces.code n t) := by
  obtain ⟨C,a,run⟩:=DeterministicEntry.computes preflight.tm stepper
  refine ⟨C*80^a,4*a,?_⟩
  intro s c v ε he hs
  dsimp only
  let D:=depth (s:=s) ε
  let n:=s+1
  let k:=indexBits n ε
  let x:=input c v ε
  let W:=width x.length n k D
  let r:=(execute preflight.tm x []).val
  let f:=trace c v ε
  have len:r.length=D+2 :=count c v he
  obtain ⟨steps,last,cost,path,halt,output⟩:=run x f W rfl
    (fun j hj=>advances c v he j (hj.trans_le len.le))
    (fun j _=>small c v ε j)
  have hits : f r.length=answer c v ε := by
    rw [len]
    change (if D+1≤D then _ else _)=_
    rw [ite_eq_right (by omega)]
  have kD:k≤D := Nat.le_mul_of_pos_left k (by unfold SeedDim;omega)
  have power : 2^D=(bins n ε)^(2*n) :=by
    change 2^(SeedDim s*k)=(2^k)^(2*n)
    rw [←pow_mul]
    apply congrArg (2^·)
    change (2*n)*k=k*(2*n)
    exact Nat.mul_comm _ _
  have budget:=base_bound x.length n k D kD
  rw [power] at budget
  refine ⟨winner c v ε,winner_valid c v ε,winner_additive c v he hs,
    BudgetBounds.bins_upper (Nat.succ_pos _) he hs,steps,last,?_,path,halt,output.trans hits⟩
  rw [len] at cost
  calc steps ≤ C*(80*(x.length+n+(bins n ε)^(2*n)+1)^4)^a :=
         cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left budget _))
       _ = _ :=by simp only [mul_pow,←pow_mul,Nat.mul_assoc,x,n]

end MostLikelyDelaunay.DeterministicMachine
