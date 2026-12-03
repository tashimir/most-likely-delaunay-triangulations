-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CandidateLists
import MostLikelyDelaunay.GridContourPeeling

namespace MostLikelyDelaunay.CandidateMiddle
open LayoutCode LayoutIndex LayoutLists CandidateLists
abbrev Data := ℕ×ℕ×List ℕ

private theorem skipped (a : ℕ) (xs : List ℕ) :
    xs.dropWhile (fun b=>b != a)=xs.drop (xs.idxOf a) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>by_cases eq:x=a <;> simp [eq,ih]

private theorem before (a : ℕ) (xs : List ℕ) :
    xs.takeWhile (fun b=>b != a)=xs.take (xs.idxOf a) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>by_cases eq:x=a <;> simp [eq,ih]

private def double : Op Data (List ℕ) := snd.R.comp LayoutFaces.twice
private def atLeft : Op Data (List ℕ) := (((fst.pair double).comp (idx injectNat)).pair double).comp drop
private def rest := atLeft.comp tail
private def segment := (snd.L.pair rest).comp (idx injectNat) |>.pair rest |>.comp take
private def raw := Op.test injectNat (atLeft.comp length) (konst 0) (konst ([] : List (List ℕ)))
  (choose ((snd.L.pair rest).comp (has injectNat)) (segment.comp single) (konst []))

private theorem actual (l r : ℕ) (xs : List ℕ) :
    raw.val (l,r,xs)=(GridContourPeeling.middle l r xs).toList := by
  let z:=(xs++xs).dropWhile (fun v=>v != l)
  have head : atLeft.val (l,r,xs)=z := (skipped l _).symm
  have restv : rest.val (l,r,xs)=z.drop 1 := by
    change (atLeft.val (l,r,xs)).tail=_;rw [head,List.drop_one]
  have seg : segment.val (l,r,xs)=(z.drop 1).takeWhile (fun v=>v != r) := by
    change take.val (((rest.val (l,r,xs)).idxOf r),rest.val (l,r,xs))=_
    rw [take_val,restv,before]
  change (if (atLeft.val (l,r,xs)).length=0 then [] else
    if (has injectNat).val (r,rest.val (l,r,xs)) then [segment.val (l,r,xs)] else [])=_
  rw [head,has_val,restv,seg]
  unfold GridContourPeeling.middle
  change _=(if z.isEmpty then none else if r∈z.drop 1 then some ((z.drop 1).takeWhile (fun v=>v != r)) else none).toList
  cases z with
  | nil=>rfl
  | cons a as=>by_cases h:r∈as <;> simp [h]

def middle : Op Data (List (List ℕ)) :=
  ⟨fun ⟨l,r,xs⟩=>(GridContourPeeling.middle l r xs).toList,raw.tm,
   fun ⟨l,r,xs⟩=>(raw.run (l,r,xs)).trans (congrArg enc (actual l r xs))⟩

end MostLikelyDelaunay.CandidateMiddle
