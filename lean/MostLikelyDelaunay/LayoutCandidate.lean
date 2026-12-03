-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CandidateMiddle

namespace MostLikelyDelaunay.LayoutCandidate
open LayoutCode LayoutLists CandidateLists
abbrev Data := ℕ×ℕ×List ℕ×List ℕ
private abbrev Trial := Data×List ℕ

private def leftV : Op Trial ℕ := fst.L
private def rightV : Op Trial ℕ := fst.R.L
private def contour : Op Trial (List ℕ) := fst.R.R.L
private def neighbors : Op Trial (List ℕ) := fst.R.R.R
private def allowed : Op Trial (List ℕ) :=
  (leftV.pair ((snd.pair (rightV.comp single)).comp app)).comp cons
private def inv [Rep α] (a : Op α Bool) : Op α Bool := choose a (konst false) (konst true)
private def both [Rep α] (a b : Op α Bool) : Op α Bool := choose a b (konst false)

private def valid : Op Trial Bool :=
  both ((leftV.pair neighbors).comp (has injectNat))
    (both ((rightV.pair neighbors).comp (has injectNat))
      (both (snd.comp nd) (both (inv ((snd.pair contour).comp (bad true)))
        (inv ((neighbors.pair allowed).comp (bad false))))))

private def P (l r : ℕ) (outline ns mid : List ℕ) : Prop :=
  l∈ns ∧ r∈ns ∧ mid.Nodup ∧ (∀w∈mid,w∉outline) ∧ (∀w∈ns,w∈l::(mid++[r]))

private instance (l r : ℕ) (outline ns mid : List ℕ) : Decidable (P l r outline ns mid) := by
  unfold P
  infer_instance

private theorem and_ok [Rep α] (a b : Op α Bool) (x : α) :
    (both a b).val x=true ↔ a.val x=true ∧ b.val x=true := by
  change (if a.val x then b.val x else false)=true ↔ _
  cases a.val x <;> simp

private theorem inv_ok [Rep α] (a : Op α Bool) (x : α) :
    (inv a).val x=true ↔ a.val x=false := by
  change (if a.val x then false else true)=true ↔ _
  cases a.val x <;> simp

private theorem valid_ok (l r : ℕ) (outline ns mid : List ℕ) :
    valid.val ((l,r,outline,ns),mid)=true ↔ P l r outline ns mid := by
  unfold valid
  simp only [and_ok,inv_ok]
  change (has injectNat).val (l,ns)=true ∧ (has injectNat).val (r,ns)=true ∧
    nd.val mid=true ∧ (bad true).val (mid,outline)=false ∧
    (bad false).val (ns,l::(mid++[r]))=false ↔ _
  simp only [has_val,decide_eq_true_eq,nd_ok,bad_true,bad_false,P]

private def filtered : Op Trial (List (List ℕ)) := choose valid (snd.comp single) (konst [])
private def trial (back : Bool) : Op Data (List (List ℕ)) :=
  let order : Op Data (List ℕ) := if back then snd.R.R.comp rev else snd.R.R
  let mids := (fst.pair (snd.L.pair order)).comp CandidateMiddle.middle
  (var.pair mids).comp filtered.flatE

private def check (l r : ℕ) (out ns order : List ℕ) : Option (List ℕ) := do
  let mid ← GridContourPeeling.middle l r order
  if P l r out ns mid then some mid else none

private theorem trial_ok (back : Bool) (l r : ℕ) (out ns : List ℕ) :
    (trial back).val (l,r,out,ns)=(check l r out ns (if back then ns.reverse else ns)).toList := by
  have aux (order : List ℕ) :
      (GridContourPeeling.middle l r order).toList.flatMap (fun mid=>
        filtered.val ((l,r,out,ns),mid))=(check l r out ns order).toList := by
    cases h:GridContourPeeling.middle l r order with
    | none=>simp [check,h]
    | some m=>
      have cond:=valid_ok l r out ns m
      change (some m).toList.flatMap (fun mid=>
        if valid.val ((l,r,out,ns),mid) then [mid] else [])=(check l r out ns order).toList
      by_cases hp:P l r out ns m <;> simp [check,h,hp,cond]
  cases back <;> exact aux _

def candidate : Op Data (List (List ℕ)) :=
  Op.test injectNat ((trial false).comp length) (konst 0) (trial true) (trial false)

theorem candidate_ok (s : GridContourPeeling.Frame ℕ) (ns : List ℕ) :
    candidate.val (s.left,s.right,s.outline,ns)=(GridContourPeeling.candidate s ns).toList := by
  let d : Data := (s.left,s.right,s.outline,ns)
  change (if ((trial false).val d).length=0 then (trial true).val d else (trial false).val d)=_
  dsimp only [d]
  rw [trial_ok,trial_ok]
  change (if (check s.left s.right s.outline ns ns).toList.length=0 then
    (check s.left s.right s.outline ns ns.reverse).toList else _) =
    ([ns,ns.reverse].findSome? (check s.left s.right s.outline ns)).toList
  cases h:check s.left s.right s.outline ns ns with
  | some m=>simp [h,List.findSome?]
  | none=>cases hr:check s.left s.right s.outline ns ns.reverse <;> simp [h,hr,List.findSome?]

end MostLikelyDelaunay.LayoutCandidate
