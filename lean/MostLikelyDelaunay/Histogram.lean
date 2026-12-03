-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.CheckerLongest
import MostLikelyDelaunay.BoxLists
import MostLikelyDelaunay.EmpiricalSelection

namespace MostLikelyDelaunay.Histogram
open LayoutCode LayoutLists WordMachine
open CompileLists (pack pack_append)
open ForestWalkCore (pair_size)

variable {α : Type} [Rep α]

private def observed : Op (List (Option α)) (List α) :=
  ((konst (0:ℕ)).pair var).comp ((snd.comp BoxLists.optionList).flatE)

private theorem observed_val (xs : List (Option α)) : observed.val xs=xs.filterMap id := by
  change xs.flatMap (fun y=>y.toList)=_
  induction xs with
  | nil=>rfl
  | cons a xs ih=>cases a <;> simp_all

private def tally [DecidableEq α] (inj : Function.Injective (@enc α _)) : Op (α×List α) ℕ :=
  ((Op.test inj fst snd (konst [true]) (konst [])).flatE).comp length

private theorem tally_val [DecidableEq α] (inj : Function.Injective (@enc α _)) (x : α) (xs : List α) :
    (tally inj).val (x,xs)=xs.count x := by
  change (xs.flatMap (fun y=>if x=y then [true] else [])).length=_
  induction xs with
  | nil=>rfl
  | cons a xs ih=>by_cases h:x=a <;> simp_all [eq_comm]

private def tagged [DecidableEq α] (inj : Function.Injective (@enc α _)) : Op (List α×α) (α×ℕ) :=
  snd.pair ((snd.pair fst).comp (tally inj))

private def pick (a b : α × ℕ) := if b.2≤a.2 then a else b

private def compareScores : Op ((α×ℕ)×(α×ℕ)) (α×ℕ) :=
  choose ((snd.R.pair fst.R).comp le) fst snd

private def transition (α : Type) [Rep α] :=
  ForestWalkCore.feed CompilePair.join (compareScores (α:=α)).tm

private theorem transition_value (a b : α×ℕ) :
    (execute (transition α) (enc a) (enc b)).val=enc (pick a b) := by
  rw [transition,ForestWalkCore.fed,CompilePair.join_ok]
  refine (compareScores.run (a,b)).trans (congrArg enc ?_)
  change (if decide (b.2≤a.2) then a else b)=pick a b
  by_cases h:b.2≤a.2 <;> simp [h,pick]

private theorem kept_size (xs : List (α×ℕ)) (a : α×ℕ) :
    (enc (xs.foldl pick a)).length≤(enc a).length+(pack enc xs).length := by
  induction xs generalizing a with
  | nil=>simp [pack]
  | cons y ys ih=>
    rw [List.foldl_cons]
    apply (ih (pick a y)).trans
    change _ ≤ (enc a).length+(CompilePair.pairWord (enc y) (pack enc ys)).length
    rw [pair_size]
    by_cases h:y.2≤a.2 <;> simp only [pick,h,ite_true,ite_false] <;> omega

private def width := FaceCost.P.times (.k 2) .var

private def fold : Op ((α×ℕ)×List (α×ℕ)) (α×ℕ) where
  val x:=x.2.foldl pick x.1
  tm:=Fold.machine (transition α) width
  run z:=by
    obtain ⟨a,xs⟩:=z
    apply Fold.exact_fold enc enc pick _ width transition_value a xs
    rintro pre rest rfl
    simp only [Fold.state,pair_size,pack_append,List.length_append,width,FaceCost.P.atN]
    have h:=kept_size pre a
    omega

def select [DecidableEq α] (inj : Function.Injective (@enc α _)) : Op (α×List (Option α)) α :=
  ((fst.pair (snd.comp observed)).comp
    (((snd.pair fst).comp (tagged inj)).pair ((snd.pair snd).comp (tagged inj).mapE))).comp (fold.comp fst)

omit [Rep α] in
private theorem count_observed [DecidableEq α] (xs : List (Option α)) (t : α) :
    (xs.filterMap id).count t=xs.count (some t) := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>cases a with
    | none=>simpa using ih
    | some x=>by_cases h:x=t <;> simp_all

omit [Rep α] in
private theorem scan_winner (f : α→ℕ) (a : α) (xs : List α) :
    ((xs.map (fun t=>(t,f t))).foldl pick (a,f a)).1=EmpiricalSelection.choose f a xs := by
  induction xs generalizing a with
  | nil=>rfl
  | cons x xs ih=>
    by_cases h:f x≤f a
    · simpa [pick,EmpiricalSelection.choose,h,Nat.not_lt.mpr h] using ih a
    · simpa [pick,EmpiricalSelection.choose,h,Nat.lt_of_not_ge h] using ih x

theorem select_val [DecidableEq α] (inj : Function.Injective (@enc α _)) (fallback : α)
    (xs : List (Option α)) :
    (select inj).val (fallback,xs)=EmpiricalSelection.validMode xs fallback := by
  let f:=fun t=>xs.count (some t)
  change (((observed.val xs).map (fun t=>(t,(tally inj).val (t,observed.val xs)))).foldl pick
    (fallback,(tally inj).val (fallback,observed.val xs))).1=_
  simp only [observed_val,tally_val,count_observed]
  exact scan_winner f fallback (xs.filterMap id)

end MostLikelyDelaunay.Histogram
