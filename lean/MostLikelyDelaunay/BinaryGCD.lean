-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.BinaryDivision

namespace MostLikelyDelaunay.BinaryGCD
open WordMachine LayoutCode BinaryOps BinarySearch
open PackedBase (bit_mono pair_size)
open CompileUnary (tally)

private def next (x : Args) : Args :=
  if x.2.n=0 then x else (x.2,⟨x.1.n%x.2.n⟩)

private def step : Op Args Args := Op.test injectN snd (konst (N.mk 0)) var
    (snd.pair BinaryDivision.remainder)
private theorem step_val (x : Args) : step.val x=next x := by
  obtain ⟨a,⟨b⟩⟩:=x
  by_cases h:b=0
  · subst b;rfl
  · have ne : N.mk b≠N.mk 0 := fun eq=>h (congrArg N.n eq)
    simp only [step,Op.test,snd,konst,ne,ite_false,next,h,Op.pair]
    exact congrArg (Prod.mk (N.mk b)) (congrArg N.mk (BinaryDivision.mod_val a ⟨b⟩))

private theorem two (x : Args) : 2*(next (next x)).2.n≤x.2.n := by
  rcases x with ⟨⟨a⟩,⟨b⟩⟩
  by_cases z:b=0
  · subst b;simp [next]
  · have p : 0<b:=Nat.pos_of_ne_zero z
    let r:=a%b
    have rb:r<b:=Nat.mod_lt _ p
    have first : next (N.mk a,N.mk b)=(N.mk b,N.mk r) := by simp [next,z,r]
    rw [first]
    by_cases hz:r=0
    · simp [next,hz]
    · have k : (next (N.mk b,N.mk r)).2.n=b%r := by simp [next,hz]
      rw [k]
      change 2*(b%r)≤b
      by_cases h:2*r≤b
      · have h' := Nat.mod_lt b (Nat.pos_of_ne_zero hz)
        omega
      · have h' : b%r=b-r := by
          rw [Nat.mod_eq_sub_mod (Nat.le_of_lt rb)]
          exact Nat.mod_eq_of_lt (by omega)
        omega

private theorem halves (t : ℕ) (x : Args) :
    2^t*((next^[2*t]) x).2.n≤x.2.n := by
  induction t generalizing x with
  | zero=>simp
  | succ t ih=>
    rw [Nat.mul_succ,Function.iterate_add_apply,pow_succ]
    have a:=ih ((next^[2]) x)
    have b:=two x
    change 2*((next^[2]) x).2.n≤x.2.n at b
    have k:=Nat.mul_le_mul_left 2 a
    calc
      2^t*2*((next^[2*t]) ((next^[2]) x)).2.n = 2*(2^t*((next^[2*t]) ((next^[2]) x)).2.n) := by ring
      _ ≤ _ := k.trans b

private theorem gcd_next (x : Args) :
    (next x).1.n.gcd (next x).2.n = x.1.n.gcd x.2.n := by
  unfold next
  split
  · rfl
  · simp only
    rw [Nat.gcd_comm,←Nat.gcd_rec,Nat.gcd_comm]

private theorem inv (t : ℕ) (x : Args) :
    ((next^[t]) x).1.n.gcd ((next^[t]) x).2.n = x.1.n.gcd x.2.n := by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [Function.iterate_succ_apply',gcd_next,ih]

private theorem bits_le (q : Args) (i : ℕ) :
    let z := (next^[i]) q
    z.1.n≤max q.1.n q.2.n ∧ z.2.n≤max q.1.n q.2.n := by
  induction i with
  | zero=>exact ⟨le_max_left ..,le_max_right ..⟩
  | succ i ih=>
    rw [Function.iterate_succ_apply']
    let z:=(next^[i]) q
    change (next z).1.n≤_ ∧ (next z).2.n≤_
    unfold next;split
    · exact ih
    · exact ⟨ih.2,(Nat.mod_le ..).trans ih.1⟩

private def count : Op Args ℕ :=
  let n := (snd.comp DigitList.unpack).comp length
  n.add n
private def W : FaceCost.P := .times (.k 4) (.plus .var (.k 1))
private def run := Fold.call BuildCircuit.input.machine count.tm (Iterate.machine step.tm W)

theorem gcd_words (q : Args) :
    (execute (Fold.thenDo run (Fold.side true)) (enc q) []).val=(q.1.n.gcd q.2.n).bits := by
  let t:=q.2.n.bits.length
  let k:=2*t
  have times : count.val q=k := by change t+t=2*t;omega
  have trace := Iterate.trace step.tm W (enc q) (tally k) (fun i=>enc ((next^[i]) q)) rfl
    (fun i _=>by rw [step.run,step_val,Function.iterate_succ_apply']) (by
      intro i _
      obtain ⟨ha,hb⟩:=bits_le q i
      have a:=bit_mono ha
      have b:=bit_mono hb
      have mx : (max q.1.n q.2.n).bits.length ≤ q.1.n.bits.length+q.2.n.bits.length := by
        rcases le_total q.1.n q.2.n with l|l
        · rw [max_eq_right l];omega
        · rw [max_eq_left l];omega
      change (CompilePair.pairWord _ _).length≤4*(((CompilePair.pairWord _ _).length+_)+1)
      simp only [pair_size]
      change 2*(next^[i] q).1.n.bits.length+1+(next^[i] q).2.n.bits.length≤4*((2*q.1.n.bits.length+1+q.2.n.bits.length+(tally k).length)+1)
      omega)
  have hsize : q.2.n<2^t := by dsimp [t];rw [Nat.size_eq_bits_len];exact Nat.size_le.mp (le_refl _)
  have stop : ((next^[k]) q).2.n=0 := by
    have h:=halves t q
    by_contra! hpos
    have h' := Nat.mul_le_mul_left (2^t) (show 1≤((next^[k]) q).2.n by omega)
    change 2^t*((next^[k]) q).2.n≤q.2.n at h
    omega
  have out:=inv k q
  rw [stop,Nat.gcd_zero_right] at out
  rw [Fold.thenDo,Compose.exact_result,run,Fold.invoke,BuildCircuit.input.correct,count.run,times]
  change (execute _ (execute _ (enc q) (tally k)).val []).val=_
  rw [trace,show (tally k).length=k by simp [tally]]
  change (execute _ (CompilePair.pairWord _ _) []).val=_
  rw [Fold.halves];exact congrArg Nat.bits out

def gcd : Op Args N := ⟨fun q=>⟨q.1.n.gcd q.2.n⟩,_,gcd_words⟩
end MostLikelyDelaunay.BinaryGCD
