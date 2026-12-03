-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.MapEnv
import MostLikelyDelaunay.Numerals
import MostLikelyDelaunay.BuildCircuit
import MostLikelyDelaunay.GraphCompare

namespace MostLikelyDelaunay.PackedAdd
open WordMachine Stacks TMTable
open CompilePair (pairWord join join_ok)
open Fold (side thenDo halves)

def value (x : Word) := x.foldr Nat.bit 0
def low (a b c : Bool) := xor (xor a b) c
def high (a b c : Bool) := (a&&b)||(a&&c)||(b&&c)
def state (c : Bool) : Fin 3 := if c then 1 else 0
def code : Code 2 := fun (q,x,r,_) =>
  if q=2 then none else
  let c:=decide (q=1)
  if x.isNone && r.isNone then some ⟨2,.keep,.keep,.keep,some c⟩ else
  let a:=x.getD false
  let b:=r.getD false
  some ⟨state (high a b c),.pop,.pop,.keep,some (low a b c)⟩

private def f (c : Bool) (x r o : Word) : Frame 2 := ⟨state c,x,r,[],o⟩
private def out (o : Word) : Frame 2 := ⟨2,[],[],[],o⟩
private def bitVal (b : Bool) := if b then 1 else 0
private theorem num (a b c : Bool) (u v w : ℕ)
    (h : w=u+v+bitVal (high a b c)) :
    Nat.bit (low a b c) w=Nat.bit a u+Nat.bit b v+bitVal c := by
  cases a <;> cases b <;> cases c <;> simp [high,low,bitVal,Nat.bit] at h ⊢ <;> omega

private theorem trace (x r : Word) (c : Bool) (o : Word) :
    ∃ z : Word,value z=value x+value r+bitVal c ∧
      Steps code (max x.length r.length+1) (f c x r o) (out (z.reverse++o)) := by
  match x,r with
  | [],[] =>
    refine ⟨[c],?_,?_⟩
    · cases c <;> rfl
    · cases c <;> exact .more rfl (.done _)
  | a::xs,[] =>
    obtain ⟨z,h,go⟩:=trace xs [] (high a false c) (low a false c::o)
    refine ⟨low a false c::z,num a false c (value xs) 0 (value z) h,?_⟩
    have step : code (frameKey (f c (a::xs) [] o))=some
        ⟨state (high a false c),.pop,.pop,.keep,some (low a false c)⟩ := by cases c <;> rfl
    have t := Steps.more step go
    simpa only [List.length_cons,List.length_nil,Nat.max_zero,List.reverse_cons,List.append_assoc,
      List.singleton_append] using t
  | [],b::rs =>
    obtain ⟨z,h,go⟩:=trace [] rs (high false b c) (low false b c::o)
    refine ⟨low false b c::z,num false b c 0 (value rs) (value z) h,?_⟩
    have step : code (frameKey (f c [] (b::rs) o))=some
        ⟨state (high false b c),.pop,.pop,.keep,some (low false b c)⟩ := by cases c <;> rfl
    have t := Steps.more step go
    simpa only [List.length_cons,List.length_nil,Nat.zero_max,List.reverse_cons,List.append_assoc,
      List.singleton_append] using t
  | a::xs,b::rs =>
    obtain ⟨z,h,go⟩:=trace xs rs (high a b c) (low a b c::o)
    refine ⟨low a b c::z,num a b c (value xs) (value rs) (value z) h,?_⟩
    have step : code (frameKey (f c (a::xs) (b::rs) o))=some
        ⟨state (high a b c),.pop,.pop,.keep,some (low a b c)⟩ := by cases c <;> rfl
    have t := Steps.more step go
    simpa only [List.length_cons,Nat.succ_max_succ,List.reverse_cons,List.append_assoc,
      List.singleton_append] using t
termination_by x.length+r.length
decreasing_by all_goals simp_wf <;> omega

def raw := compile (control code) 2
theorem raw_sum (x r : Word) : value (execute raw x r).val=value x+value r := by
  obtain ⟨z,h,go⟩:=trace x r false []
  have time : 2*(max x.length r.length+1)≤(x.length+r.length+2)^2 := by
    have m:max x.length r.length≤x.length+r.length:=Nat.max_le.mpr ⟨by omega,by omega⟩
    nlinarith
  have run:=execute_stack code 2 x r go rfl time
  change (execute raw x r).val=(z.reverse++[]).reverse at run
  simpa [run,bitVal] using h

private def normalize := thenDo join (thenDo Numerals.machine (side true))
private theorem normalized (x : Word) : (execute normalize x []).val=(value x).bits := by
  rw [normalize,thenDo,Compose.exact_result,Compose.exact_result,join_ok]
  change (execute (side true) (execute Numerals.machine (TMRegisterScan.bank [x]) []).val []).val=_
  rw [Numerals.canonical_fields,←GraphSearch.bank_bits]
  exact halves true _ _

theorem read_bits (n : ℕ) : value n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero=>rfl
  | bit b n nz ih=>rw [Nat.bits_append_bit n b nz];change Nat.bit b (value n.bits)=_;rw [ih]

def machine := MapEnv.feed raw normalize
theorem add_ok (a b : ℕ) : (execute machine a.bits b.bits).val=(a+b).bits := by
  rw [machine,MapEnv.feed_ok,normalized,raw_sum,read_bits,read_bits]

end MostLikelyDelaunay.PackedAdd
