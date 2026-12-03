-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.TMCall

namespace MostLikelyDelaunay.TMRegisterScan
open WordMachine StackTape TMTable TMCall
open Stacks (Instruction Code Steps frameKey advance)

def record : Word → Word
  | []=>[false]
  | b::bs=>true::b::record bs

def bank (vs : List Word) : Word := vs.flatMap record

def copyX (q : State 2) (b : Bool) : Instruction 2 := ⟨q,.pop,.push b,.keep,none⟩

def scan : Code 2 := fun (q,x,_,_)=>do
  let b ← x
  if q=0 then some (copyX (if b then 1 else 2) b)
  else if q=1 then some (copyX 0 b) else none

private theorem scan_steps (v x r w o : Word) : Steps scan (record v).length
    (frame 0 ⟨record v++x,r,w,o⟩) (frame 2 ⟨x,(record v).reverse++r,w,o⟩) := by
  induction v generalizing r with
  | nil=>exact .more rfl (.done _)
  | cons b bs ih=>
    have path := Steps.more (g:=scan) (f:=frame 0 ⟨record (b::bs)++x,r,w,o⟩)
      (i:=copyX 1 true) rfl (Steps.more (i:=copyX 0 b) rfl (ih (b::true::r)))
    simpa only [record,List.length_cons,List.reverse_cons,List.singleton_append,List.append_assoc,List.cons_append,List.nil_append]
      using path

theorem scan_ok (v x r w o : Word) : Contract (fromStacks scan) (2*(record v).length)
    ⟨record v++x,r,w,o⟩ ⟨x,(record v).reverse++r,w,o⟩ := by
  apply of_steps scan _ _ (scan_steps v x r w o)
  cases x <;> rfl

def restore : Code 0 := fun (_,_,r,_)=>r.map (fun b=>⟨0,.push b,.pop,.keep,none⟩)

private theorem restore_steps (r x w o : Word) : Steps restore r.length
    (frame 0 ⟨x,r,w,o⟩) (frame 0 ⟨r.reverse++x,[],w,o⟩) := by
  induction r generalizing x with
  | nil=>exact .done _
  | cons b bs ih=>
    have path:=Steps.more (g:=restore) (f:=frame 0 ⟨x,b::bs,w,o⟩)
      (i:=⟨0,.push b,.pop,.keep,none⟩) rfl (ih (b::x))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using path

theorem restore_ok (r x w o : Word) : Contract (fromStacks restore) (2*r.length)
    ⟨x,r,w,o⟩ ⟨r.reverse++x,[],w,o⟩ :=
  of_steps restore _ _ (restore_steps r x w o) rfl

def focus : ℕ→Routine
  | 0=>skip
  | j+1=>seq (fromStacks scan) (focus j)

theorem focus_ok (vs : List Word) (x r w o : Word) :
    Contract (focus vs.length) (2*(bank vs).length+vs.length)
      ⟨bank vs++x,r,w,o⟩ ⟨x,(bank vs).reverse++r,w,o⟩ := by
  induction vs generalizing r with
  | nil=>exact skip_ok _
  | cons a as ih=>
    have first:=scan_ok a (bank as++x) r w o
    have second:=ih ((record a).reverse++r)
    have path:=first.seq second
    simp only [bank,List.flatMap_cons,List.length_append,List.length_cons,List.reverse_append,List.append_assoc,focus]
    have eq : 2*((record a).length+(bank as).length)+(as.length+1)=
      2*(record a).length+(2*(bank as).length+as.length+1) := by omega
    simpa only [bank] using eq ▸ path

end MostLikelyDelaunay.TMRegisterScan
