-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Histogram
import MostLikelyDelaunay.CellHalting

namespace MostLikelyDelaunay.Histogram
open LayoutCode WordMachine CompileLists CompilePair

private theorem split_words {x y s t : Word} (h : pairWord x y=pairWord s t) : x=s ∧ y=t := by
  have a:=congrArg (fun w=>(execute (Fold.side true) w []).val) h
  have b:=congrArg (fun w=>(execute (Fold.side false) w []).val) h
  simpa only [Fold.halves,ite_true,ite_false,Bool.false_eq_true] using And.intro a b

theorem inject_pair {α β : Type} [Rep α] [Rep β] (a : Function.Injective (@enc α _))
    (b : Function.Injective (@enc β _)) : Function.Injective (@enc (α×β) _) := by
  rintro ⟨x,y⟩ ⟨s,t⟩ h
  obtain ⟨hx,hy⟩:=split_words (show pairWord (enc x) (enc y)=pairWord (enc s) (enc t) from h)
  exact Prod.ext (a hx) (b hy)

private theorem cons_nonempty {α : Type} [Rep α] (x : α) (xs : List α) : enc (x::xs)≠[] := by
  change pairWord (enc x) (pack enc xs)≠[]
  intro h
  have e:=congrArg List.length h
  rw [ForestWalkCore.pair_size] at e
  simp only [List.length_nil] at e
  omega

theorem inject_list {α : Type} [Rep α] (inj : Function.Injective (@enc α _)) :
    Function.Injective (@enc (List α) _) := by
  intro xs
  induction xs with
  | nil=>
    intro ys h
    cases ys with
    | nil=>rfl
    | cons y ys=>exact (cons_nonempty y ys h.symm).elim
  | cons x xs ih=>
    intro ys h
    cases ys with
    | nil=>exact (cons_nonempty x xs h).elim
    | cons y ys=>
      change pairWord (enc x) (enc xs)=pairWord (enc y) (enc ys) at h
      obtain ⟨hx,hy⟩:=split_words h
      rw [inj hx,ih hy]

abbrev FaceKey := List (ℕ×ℕ×ℕ)
def faces : Op (FaceKey×List (Option FaceKey)) FaceKey :=
  select (inject_list (inject_pair injectNat (inject_pair injectNat injectNat)))

theorem faces_val (f : FaceKey) (xs : List (Option FaceKey)) :
    faces.val (f,xs)=EmpiricalSelection.validMode xs f := select_val _ f xs

theorem faces_halt :
    ∃ C d : ℕ,∀ (f : FaceKey) (xs : List (Option FaceKey)),
    let w:=enc (f,xs)
    let R:=CellHalting.routine faces.tm
    ∃ k z,k≤C*(w.length+1)^d ∧
      TMTable.Runs R.control k (WordMachine.start (TMTable.compile R.control 0) w []) z ∧
      R.control (TMTable.key z)=none ∧ z.outRev.reverse=enc (EmpiricalSelection.validMode xs f) := by
  obtain ⟨C,d,h⟩:=CellHalting.polynomial_steps faces.tm
  refine ⟨C,d,fun f xs=>?_⟩
  obtain ⟨k,z,steps,path,halt,out⟩:=h (enc (f,xs)) []
  rw [faces.run,faces_val] at out
  exact ⟨k,z,by simpa using steps,path,halt,out⟩

end MostLikelyDelaunay.Histogram
