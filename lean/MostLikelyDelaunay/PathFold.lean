-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PathScan

namespace MostLikelyDelaunay.PathFold
open WordMachine PathScan CompilePair CompileLists Fold
open PrecisionWords (mk mk_ok)
open FaceCost (P)

private theorem pack_cons (x : Word) (xs : List Word) :
    (pack id (x::xs)).length=2*x.length+1+(pack id xs).length := by
  change (TMRegisterScan.record x++pack id xs).length=_
  rw [List.length_append,Bootstrap.record_size]

private theorem tail_le (s : List Word) : (pack id s.tail).length≤(pack id s).length := by
  cases s with
  | nil=>rfl
  | cons w s=>rw [pack_cons];simp

private theorem growth (v : Word) (s : List Word) :
    (pack id (update v s)).length≤(pack id s).length+(2*v.length+3) := by
  have h:=tail_le s
  unfold update
  split
  · rw [pack_cons,List.length_cons];omega
  · split
    · omega
    · rw [pack_cons,List.length_cons];omega

private theorem step_growth (s : Frame) (x : Word) :
    (advance s x).1=s.1 ∧ (pack id (advance s x).2.2).length≤(pack id s.2.2).length+3*(2*x.length+1) := by
  have a:=growth x.tail s.2.2
  have b:x.tail.length≤x.length:=by cases x <;> simp
  unfold advance
  split
  · exact ⟨rfl,by omega⟩
  · split <;> exact ⟨rfl,by dsimp only;omega⟩

private theorem sum (xs : List Word) (s : Frame) :
    (xs.foldl advance s).1=s.1 ∧
    (pack id (xs.foldl advance s).2.2).length≤(pack id s.2.2).length+3*(pack id xs).length := by
  induction xs generalizing s with
  | nil=>exact ⟨rfl,le_rfl⟩
  | cons a as ih=>
    have one:=step_growth s a
    have more:=ih (advance s a)
    rw [List.foldl_cons,pack_cons]
    exact ⟨more.1.trans one.1,by omega⟩

private theorem state_len (s : Frame) (items : List Word) :
    (state acc id s items).length=4*s.1.length+2*(pack id s.2.2).length+(pack id items).length+9 := by
  simp only [state,acc,pairWord,List.length_append,Bootstrap.record_size,List.length_cons,List.length_nil]
  omega

def width : P := .times (.k 7) (.plus .var (.k 1))
def machine := thenDo (mk (mk (side true) (EmptyMachine.fixed (pairWord [false] []))) (side false))
  (Fold.machine PathScan.step width)

theorem fold (key : Word) (list : List Word) :
    (execute machine (pairWord key (pack id list)) []).val=acc (list.foldl advance (key,false,[])) := by
  have h:=exact_fold acc id advance PathScan.step width step_ok (key,false,[]) list
  have init : (execute (mk (mk (side true) (EmptyMachine.fixed (pairWord [false] []))) (side false))
      (pairWord key (pack id list)) []).val=state acc id (key,false,[]) list := by
    simp only [mk_ok,halves,ite_true,Bool.false_eq_true,ite_false,EmptyMachine.fixed_ok];rfl
  rw [machine,thenDo,Compose.exact_result,init,h]
  intro pre rest eq
  subst list
  have z:=sum pre (key,false,[])
  have cap : (pack id (pre.foldl advance (key,false,[])).2.2).length≤3*(pack id pre).length := by simpa only [show (pack id ([] : List Word)).length=0 from rfl,Nat.zero_add] using z.2
  simp only [state_len,z.1,pack_append,List.length_append,width,P.atN]
  change _≤7*(4*key.length+2*0+((pack id pre).length+(pack id rest).length)+9+(pre.length+rest.length)+1)
  omega

end MostLikelyDelaunay.PathFold
