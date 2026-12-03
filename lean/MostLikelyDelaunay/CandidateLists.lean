-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.LayoutLists
import MostLikelyDelaunay.LayoutFaces

namespace MostLikelyDelaunay.CandidateLists
open LayoutCode LayoutLists LayoutIndex

def single [Rep α] : Op α (List α) := (var.pair (konst [])).comp cons
theorem single_val [Rep α] (x : α) : single.val x=[x] := rfl

theorem boolInject : Function.Injective (@enc Bool _) := by intro x y h;exact (List.cons.inj h).1
theorem nsInject : Function.Injective (@enc (List ℕ) _) := LayoutFaces.bank_inj _ injectNat

def has [Rep α] [DecidableEq α] (inj : Function.Injective (@enc α _)) : Op (α×List α) Bool :=
  Op.test injectNat (idx inj) (snd.comp length) (konst false) (konst true)
theorem has_val [Rep α] [DecidableEq α] (inj : Function.Injective (@enc α _)) (a : α) (xs : List α) :
    (has inj).val (a,xs)=decide (a∈xs) := by
  change (if xs.idxOf a=xs.length then false else true)=_
  by_cases h:a∈xs
  · have lt:=List.idxOf_lt_length_of_mem h
    simp [h,Nat.ne_of_lt lt]
  · simp [h]

private def statuses : Op (List ℕ×List ℕ) (List Bool) :=
  (snd.pair fst).comp (((snd.pair fst).comp (has injectNat)).mapE)

private theorem flags (a b : List ℕ) : statuses.val (a,b)=a.map (fun x=>decide (x∈b)) := by
  change a.map (fun x=>(has injectNat).val (x,b))=_
  simp only [has_val]

def bad (mark : Bool) : Op (List ℕ×List ℕ) Bool :=
  ((konst mark).pair statuses).comp (has boolInject)

theorem bad_false (a b : List ℕ) : (bad false).val (a,b)=false ↔ ∀ x∈a,x∈b := by
  change (has boolInject).val (false,statuses.val (a,b))=false ↔ _
  rw [has_val,flags]
  simp

theorem bad_true (a b : List ℕ) : (bad true).val (a,b)=false ↔ ∀ x∈a,x∉b := by
  change (has boolInject).val (true,statuses.val (a,b))=false ↔ _
  rw [has_val,flags]
  simp

def nd : Op (List ℕ) Bool := Op.test nsInject (dedup injectNat) var (konst true) (konst false)

theorem nd_ok (xs : List ℕ) : nd.val xs=true ↔ xs.Nodup := by
  change (if xs.dedup=xs then true else false)=true ↔ _
  by_cases h:xs.Nodup
  · have hd : xs.dedup=xs:=by simpa using h.dedup
    simp [h,hd]
  · have ne : xs.dedup≠xs:=fun eq=>h (eq ▸ List.nodup_dedup xs)
    simp [h,ne]

def take [Rep α] : Op (ℕ×List α) (List α) :=
  (((snd.comp length).pair fst).comp sub |>.pair (snd.comp rev)).comp (drop.comp rev)

theorem take_val [Rep α] (n : ℕ) (xs : List α) : take.val (n,xs)=xs.take n := by
  change (xs.reverse.drop (xs.length-n)).reverse=_
  rw [←List.reverse_take,List.reverse_reverse]

end MostLikelyDelaunay.CandidateLists
