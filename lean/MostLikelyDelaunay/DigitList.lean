-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.BinaryOps

namespace MostLikelyDelaunay.DigitList
open WordMachine Stacks TMTable LayoutCode
open CompileLists (pack)
open CompileUnary (flag)
open BinaryOps

def code : Code 2 := fun (q,x,_,_) =>
  if q=0 then x.map (fun _ => ⟨1,.keep,.keep,.keep,some true⟩)
  else if q=1 then x.map (fun b => ⟨2,.pop,.keep,.keep,some b⟩)
  else some ⟨0,.keep,.keep,.keep,some false⟩

private def f (xs o : Word) : Frame 2 := ⟨0,xs,[],[],o⟩
private theorem trace (xs o : Word) : Steps code (3*xs.length)
    (f xs o) (f [] ((pack flag xs).reverse++o)) := by
  induction xs generalizing o with
  | nil => exact .done _
  | cons b xs ih =>
    have h := ih (false::b::true::o)
    have p := Steps.more (g:=code) (f:=f (b::xs) o) (i:=⟨1,.keep,.keep,.keep,some true⟩) rfl
       (Steps.more (i:=⟨2,.pop,.keep,.keep,some b⟩) rfl
         (Steps.more (i:=⟨0,.keep,.keep,.keep,some false⟩) rfl h))
    have e : pack flag (b::xs) = true::b::false::pack flag xs := rfl
    simpa only [e,List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,List.length_cons,Nat.mul_succ,Nat.add_assoc] using p

def machine := compile (control code) 3
theorem digits (xs : Word) : (execute machine xs []).val=pack flag xs := by
  have run := execute_stack code 3 xs [] (trace xs []) (by rfl)
    (by simp only [List.length_nil,Nat.add_zero]; nlinarith [Nat.zero_le (xs.length^3),Nat.zero_le (xs.length^2)] : 2*(3*xs.length)≤(xs.length+([]:Word).length+2)^3)
  simpa only [machine,List.append_nil,List.reverse_reverse,f] using run

def unpack : Op N (List Bool) := ⟨fun x=>x.n.bits,machine,fun x=>digits x.n.bits⟩

end MostLikelyDelaunay.DigitList
