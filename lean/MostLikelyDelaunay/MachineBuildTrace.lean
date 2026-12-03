-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.FoldReverse

namespace MostLikelyDelaunay.MachineBuildTrace
open WordMachine CompilePair CompileLists CompileStructural Fold
open FaceCost (P)

theorem next_word (op : Machine) (s x rest : Word) :
    (execute (step op) (pairWord s (pairWord x rest)) []).val=
      pairWord (execute op s x).val rest := by
  simp only [step,invoke,headM,tailM,thenDo,Compose.exact_result,halves,
    ite_true,Bool.false_eq_true,ite_false,join_ok]

theorem fold (b : Encoding α) (op : Machine) (W : P) (xs : List α) (acc : List α → Word)
    (update : ∀ pre x rest,xs=pre++x::rest →
      (execute op (acc pre) (b x)).val=acc (pre++[x]))
    (bounded : ∀ pre rest,xs=pre++rest →
      (pairWord (acc pre) (pack b rest)).length≤W.atN ((pairWord (acc []) (pack b xs)).length+xs.length)) :
    (execute (Fold.machine op W) (pairWord (acc []) (pack b xs)) []).val=acc xs := by
  let w:=pairWord (acc []) (pack b xs)
  let trace (i : ℕ):=pairWord (acc (xs.take i)) (pack b (xs.drop i))
  have advance (i : ℕ) (hi : i<xs.length) : (execute (step op) (trace i) []).val=trace (i+1) := by
    have split : xs.drop i=xs[i]::xs.drop (i+1):=(List.getElem_cons_drop ..).symm
    have whole : xs=xs.take i++xs[i]::xs.drop (i+1):=by rw [←split,List.take_append_drop]
    have more : xs.take (i+1)=xs.take i++[xs[i]]:=by rw [List.take_add_one,List.getElem?_eq_getElem hi];rfl
    unfold trace
    rw [split,more]
    exact (next_word op _ _ _).trans (congrArg (fun a=>pairWord a _) (update _ _ _ whole))
  have cap (i : ℕ) : (trace i).length≤W.atN (w.length+xs.length) :=
    bounded (xs.take i) (xs.drop i) (List.take_append_drop _ _).symm
  have run:=Iterate.trace (step op) W w (List.replicate xs.length true) trace
    (by simp [trace,w]) (fun i hi=>advance i (by simpa using hi))
    (fun i _=>by simpa only [List.length_replicate] using cap i)
  rw [Fold.machine,thenDo,Compose.exact_result,KeepLeft.exact_result,
    Compose.exact_result]
  rw [show (execute (side false) w []).val=pack b xs from halves false _ _,count,run]
  simp [trace,halves]

def reversing (op : Machine) (W : P) :=
  thenDo (call (side true) (thenDo (side false) FoldReverse.machine) join) (Fold.machine op W)

theorem right (b : Encoding α) (op : Machine) (W : P) (xs : List α) (acc : List α → Word)
    (update : ∀ pre x tail,xs=pre++x::tail →
      (execute op (acc tail) (b x)).val=acc (x::tail))
    (bounded : ∀ pre tail,xs=pre++tail →
      (pairWord (acc tail) (pack b pre.reverse)).length≤W.atN ((pairWord (acc []) (pack b xs)).length+xs.length)) :
    (execute (reversing op W) (pairWord (acc []) (pack b xs)) []).val=acc xs := by
  rw [reversing,thenDo,Compose.exact_result,invoke,Compose.exact_result]
  rw [show (execute (side true) (pairWord (acc []) (pack b xs)) []).val=acc [] from halves true _ _,
    show (execute (side false) (pairWord (acc []) (pack b xs)) []).val=pack b xs from halves false _ _,
    FoldReverse.exact_reverse,join_ok]
  have h:=fold b op W xs.reverse (fun pre=>acc pre.reverse)
  simp only [List.reverse_nil,List.reverse_reverse] at h
  apply h
  · rintro pre x rest eq
    have e:=congrArg List.reverse eq
    simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at e
    simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append] using update _ _ _ e
  · rintro pre rest eq
    have e:=congrArg List.reverse eq
    simp only [List.reverse_reverse,List.reverse_append] at e
    have z:=bounded _ _ e
    simpa only [List.reverse_reverse,List.reverse_nil,List.length_reverse,pairWord,List.length_append,FoldReverse.pack_reverse] using z

end MostLikelyDelaunay.MachineBuildTrace
