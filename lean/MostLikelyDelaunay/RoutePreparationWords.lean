-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.VisibilityWalkCost

namespace MostLikelyDelaunay.RoutePreparation

open BarOutline OutlineCost BitArithmeticWords BitArithmeticSigned

def W (B : ℕ) := word (B+40)

theorem exact_shift {B : ℕ} {a d : ℤ} (ha : InRange B a) (hd : -20≤d ∧ d≤20) :
    (plus (W B) a d).val=a+d := by
  apply plus_exact
  have := fits (B+40)
  rcases ha with ⟨_,_⟩; unfold W; omega

def order (up : Bool) (x y : Arm) := if up then decide (y.1≤x.1) else decide (x.1≤y.1)

def compare (w : ℕ) (up : Bool) (x y : Arm) : Meter Bool :=
  let d := plus w x.1 (-y.1)
  ⟨if up then decide (0≤d.val) else decide (d.val≤0),d.cost+2*w+6⟩

theorem compare_correct {B : ℕ} {x y : Arm} (up : Bool) (hx : InBox B x) (hy : InBox B y) :
    (compare (W B) up x y).val=order up x y := by
  have cap := fits (B+40)
  obtain ⟨_,_,_,_⟩ := hx; obtain ⟨_,_,_,_⟩ := hy
  have d := plus_exact (W B) x.1 (-y.1) (by simp; unfold W; omega)
  simp only [compare,order,d,← sub_eq_add_neg]
  cases up <;> simp

def pairSort (w : ℕ) (up : Bool) (x y : Arm) : Meter (Arm×Arm) :=
  let c := compare w up x y
  ⟨if c.val then (x,y) else (y,x),c.cost+8*w+12⟩

def tiny (w : ℕ) (up : Bool) : List Arm → Meter (List Arm)
  | [] => ⟨[],4⟩
  | [a] => ⟨[a],4*w+8⟩
  | [a,b] =>
    let r := pairSort w up a b
    ⟨[r.val.1,r.val.2],r.cost+8*w+10⟩
  | [a,b,c] =>
    let r := pairSort w up a b
    let k := compare w up r.val.1 c
    let j := compare w up r.val.2 c
    ⟨if k.val then (if j.val then [r.val.1,r.val.2,c] else [r.val.1,c,r.val.2])
      else [c,r.val.1,r.val.2],r.cost+k.cost+j.cost+16*w+22⟩
  | _ => ⟨[],4⟩

theorem sort_cost (w : ℕ) (up : Bool) (xs : List Arm) : (tiny w up xs).cost≤300*w+140 := by
  rcases xs with _|⟨a, _|⟨b, _|⟨c, _|⟨d,ds⟩⟩⟩⟩ <;>
    simp only [tiny,pairSort,compare,plus_cost] <;> omega

private theorem sort2 (f : Arm→Arm→Bool) (a b : Arm) :
    [a,b].mergeSort f = (if f a b then [a,b] else [b,a]) := by
  rw [List.mergeSort]
  simp [List.MergeSort.Internal.splitInTwo_fst,List.MergeSort.Internal.splitInTwo_snd,List.merge]

private theorem sort3 (f : Arm→Arm→Bool) (a b c : Arm) :
    [a,b,c].mergeSort f = List.merge ([a,b].mergeSort f) [c] f := by
  rw [List.mergeSort]
  simp [List.MergeSort.Internal.splitInTwo_fst,List.MergeSort.Internal.splitInTwo_snd]

theorem tiny_exact {B : ℕ} (up : Bool) (xs : List Arm) (short : xs.length≤3) (box : ∀ a∈xs, InBox B a) :
    (tiny (W B) up xs).val=xs.mergeSort (order up) := by
  rcases xs with _|⟨a, _|⟨b, _|⟨c, _|⟨d,ds⟩⟩⟩⟩
  · simp [tiny]
  · simp [tiny]
  · have ab := compare_correct up (box a (by simp)) (box b (by simp))
    simp only [tiny,pairSort,ab,sort2]; split <;> rfl
  · have aa := box a (by simp)
    have bb := box b (by simp)
    have cc := box c (by simp)
    cases ab : order up a b <;> cases ac : order up a c <;> cases bc : order up b c <;>
      simp [tiny,pairSort,compare_correct up aa bb,compare_correct up aa cc,compare_correct up bb cc,
        sort3,sort2,ab,ac,bc]
  · simp at short; omega

def mapMtr {α β : Type} (copy : ℕ) (f : α → Meter β) : List α → Meter (List β)
  | [] => ⟨[],2⟩
  | a::as => let x := f a; let t := mapMtr copy f as; ⟨x.val::t.val,x.cost+t.cost+copy⟩

theorem map_val {α β : Type} (copy : ℕ) (f : α → Meter β) (xs : List α) :
    (mapMtr copy f xs).val=xs.map (fun x => (f x).val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapMtr,ih]

theorem map_cost {α β : Type} (copy : ℕ) (f : α → Meter β) {xs : List α} {C : ℕ}
    (budget : ∀ x∈xs, (f x).cost≤C) : (mapMtr copy f xs).cost≤2+xs.length*(C+copy) := by
  induction xs with
  | nil => simp [mapMtr]
  | cons a xs ih =>
    have t := ih (fun x hx => budget x (.tail a hx)); have v := budget a (.head _)
    simp only [mapMtr,List.length_cons,Nat.succ_mul]; omega

end MostLikelyDelaunay.RoutePreparation
