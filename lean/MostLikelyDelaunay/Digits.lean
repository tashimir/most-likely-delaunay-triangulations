-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.PrecisionWords
import MostLikelyDelaunay.BuildCircuit
import MostLikelyDelaunay.Fold
import Mathlib.Data.Nat.Bits

namespace MostLikelyDelaunay.Digits
open WordMachine Stacks TMTable CompileUnary BuildCircuit
open GraphScan (Pass scan)
open CompilePair (pairWord)
open Fold (call invoke)

def subtract : Stacks.Code 0 := fun (_,x,r,_)=>x.map (fun _=>
  ⟨0,.pop,.pop,.keep,if r.isSome then none else some true⟩)

private theorem subs (a b : ℕ) (o : Word) : Steps subtract a
    ⟨0,tally a,tally b,[],o⟩ ⟨0,[],tally (b-a),[],tally (a-b)++o⟩ := by
  induction a generalizing b o with
  | zero=>simp [tally,Steps.done]
  | succ a ih=>
    cases b with
    | zero=>
      have p:=Steps.more (g:=subtract) (f:=(⟨0,tally (a+1),[],[],o⟩ : Frame 0))
        (i:=⟨0,.pop,.pop,.keep,some true⟩) rfl (ih 0 (true::o))
      simpa only [Nat.zero_sub,Nat.sub_zero,tally,List.replicate_succ',List.append_assoc,
        List.singleton_append,List.replicate_zero] using p
    | succ b=>
      have step:=Steps.more (g:=subtract) (f:=(⟨0,tally (a+1),tally (b+1),[],o⟩ : Frame 0))
        (i:=⟨0,.pop,.pop,.keep,none⟩) rfl (ih b o)
      simpa only [Nat.succ_sub_succ_eq_sub] using step

def subM := compile (control subtract) 2
theorem sub_ok (a b : ℕ) : (execute subM (tally a) (tally b)).val=tally (a-b) := by
  have h:=subs a b []
  simp only [List.append_nil] at h
  apply Eq.trans (execute_stack subtract 2 _ _ h ?_ ?_)
  · simp [tally]
  · rfl
  · simp only [tally,List.length_replicate]; nlinarith [Nat.zero_le (a*a),Nat.zero_le (b*b)]

def zeros : Pass 0 where
  move _ _ := (0,some false)
  finish _ := none
private theorem zeros_ok (n : ℕ) : scan zeros 0 (tally n)=List.replicate n false := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg (false::·) ih

def WireCat (a b : Wire) : Wire :=
  ⟨fun w=>a.val w++b.val w,PrecisionWords.cat a.machine b.machine,fun w=>by
    rw [PrecisionWords.cat_ok,a.correct,b.correct]⟩

def K (w : Word) : Wire := ⟨fun _=>w,EmptyMachine.fixed w,fun a=>EmptyMachine.fixed_ok w a []⟩
def diff := call input.L.machine input.R.machine subM

private theorem bitsPow (k : ℕ) : (2^k).bits=List.replicate k false++[true] := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [pow_succ,Nat.mul_comm,←Nat.bit_false_apply,Nat.bits_append_bit _ _ (by
      intro z; exact (Nat.ne_of_gt (pow_pos (by decide : 0<2) _) z).elim),ih,List.replicate_succ]
    rfl

def pow2 := (WireCat (input.apply (GraphScan.machine zeros)) (K [true])).machine
theorem pow2_ok (k : ℕ) : (execute pow2 (tally k) []).val=(2^k).bits := by
  rw [pow2,Wire.correct,bitsPow]
  change (execute (GraphScan.machine zeros) (tally k) []).val++[true]=_
  rw [GraphScan.execute_scan,zeros_ok]

private theorem bitsOnes (d : ℕ) : (2^d-1).bits=tally d := by
  induction d with
  | zero=>rfl
  | succ d ih=>
    have eq:2^(d+1)-1=Nat.bit true (2^d-1) := by
      rw [pow_succ,Nat.bit_true_apply]
      have pos:=Nat.pow_pos (by decide : 0<2) (n:=d)
      omega
    rw [eq,Nat.bits_append_bit _ _ (by simp),ih]
    rfl

private theorem band (d j : ℕ) (hd : 0<d) :
    (2^(j+d)-2^j).bits=List.replicate j false++tally d := by
  induction j with
  | zero=>simpa only [Nat.zero_add,pow_zero,List.replicate_zero,List.nil_append] using bitsOnes d
  | succ j ih=>
    have lt : 2^j<2^(j+d):=Nat.pow_lt_pow_right (by decide) (by omega)
    have eq : 2^(j+1+d)-2^(j+1)=Nat.bit false (2^(j+d)-2^j) := by
      rw [show j+1+d=(j+d)+1 by omega,pow_succ,pow_succ,Nat.bit_false_apply]
      omega
    rw [eq,Nat.bits_append_bit _ _ (by intro z;omega),ih,List.replicate_succ]
    rfl

private def segment := input.L.test input.R (K [])
  (WireCat (input.R.apply (GraphScan.machine zeros)) (input.apply diff))
def segmentM := segment.machine

theorem segment_ok (a b : ℕ) (h : b≤a) :
    (execute segmentM (pairWord (tally a) (tally b)) []).val=(2^a-2^b).bits := by
  have inj : Function.Injective tally := by
    intro i j eq;simpa only [tally,List.length_replicate] using congrArg List.length eq
  rw [segmentM,segment,Wire.correct,val_test]
  simp only [Wire.L,Wire.R,val_side,val_input,proj,Bool.false_eq_true,ite_false,ite_true,inj.eq_iff]
  by_cases eq:a=b
  · subst a;simp [K]
  · rw [ite_eq_right eq]
    simp only [WireCat,val_apply,val_side,val_input]
    simp only [proj,Bool.false_eq_true,ite_false,GraphScan.execute_scan,zeros_ok,diff,invoke,
      Wire.correct,Wire.L,Wire.R,val_side,val_input,ite_true,sub_ok]
    simpa only [Nat.add_sub_of_le h] using (band (a-b) b (by omega)).symm

end MostLikelyDelaunay.Digits
