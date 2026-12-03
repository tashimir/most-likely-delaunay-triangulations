-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.RegisterLink
import MostLikelyDelaunay.RegisterLayout

namespace MostLikelyDelaunay.TapeCopy
open WordMachine Registers TMTable StackTape

private def sweep (b : Bool) : Instruction 1 3 :=⟨0,![.pop,.keep,.push b],none⟩
private def spread (b : Bool) : Instruction 1 3 :=⟨1,![.push b,.push b,.pop],none⟩
private def turn : Instruction 1 3 :=⟨1,fun _=>.keep,none⟩

def code : Code 1 3 := fun q heads=>if q=0 then
  some (match heads 0 with | some b=>sweep b | none=>turn)
  else (heads 2).map spread

def view (q : State 1) (x y t out : Word) : Frame 1 3:=⟨q,![x,y,t],out⟩

private theorem front (x y t out : Word) : Steps code (x.length+1) (view 0 x y t out)
    (view 1 [] y (x.reverse++t) out) := by
  induction x generalizing t with
  | nil=>
    exact .more (i:=turn) rfl (by exact .done _)
  | cons b xs ih=>
    apply Steps.more (i:=sweep b)
    · rfl
    · have eq:advance (view 0 (b::xs) y t out) (sweep b)=view 0 xs y (b::t) out := by
        apply congrArg (fun w=>(⟨0,w,out⟩ : Frame 1 3));funext j;fin_cases j <;> rfl
      rw [eq]
      simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using ih (b::t)

private theorem back (x y t out : Word) : Steps code t.length (view 1 x y t out)
    (view 1 (t.reverse++x) (t.reverse++y) [] out) := by
  induction t generalizing x y with
  | nil=>exact .done _
  | cons b ts ih=>
    apply Steps.more (i:=spread b)
    · rfl
    · have eq:advance (view 1 x y (b::ts) out) (spread b)=view 1 (b::x) (b::y) ts out := by
        apply congrArg (fun w=>(⟨1,w,out⟩ : Frame 1 3));funext j;fin_cases j <;> rfl
      rw [eq]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (b::x) (b::y)

theorem copies (x out : Word) : Steps code (2*x.length+1) (view 0 x [] [] out) (view 1 x x [] out) := by
  have f:=front x [] [] out
  rw [List.append_nil] at f
  have b:=back [] [] x.reverse out
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at b
  have both:=RegisterLink.append _ f b
  exact (show x.length+1+x.length=2*x.length+1 by omega) ▸ both

theorem halts (x out : Word) : action code (view 1 x x [] out)=none :=rfl

end MostLikelyDelaunay.TapeCopy
