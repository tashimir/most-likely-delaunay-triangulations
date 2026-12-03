-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Marks

namespace MostLikelyDelaunay.MarkAxis
open LayoutCode LayoutLists LayoutFrameTools Marks BinaryOps
open WordMachine Fold

private def inc : Op N N := (var.pair (konst (N.mk 1))).comp plus

def binary : Op ℕ N where
  val i:=⟨i⟩
  tm:=call (EmptyMachine.fixed []) BuildCircuit.input.machine (Iterate.machine inc.tm .var)
  run k:=by
    rw [invoke,EmptyMachine.fixed_ok,BuildCircuit.input.correct]
    change (execute _ [] (CompileUnary.tally k)).val=k.bits
    have h:=Iterate.trace inc.tm .var [] (CompileUnary.tally k) Nat.bits rfl
      (fun i _=>inc.run ⟨i⟩) (fun i hi=>by
        rw [Nat.size_eq_bits_len]
        apply Nat.size_le.mpr
        apply lt_of_lt_of_le (show i<2^i from Nat.lt_two_pow_self)
        apply Nat.pow_le_pow_right (by decide)
        simpa only [FaceCost.P.atN,List.length_nil,Nat.zero_add] using hi)
    simpa [CompileUnary.tally] using h

def shift (up : Bool) : Op (Zed × N) Zed :=
  if up then ((fst.L.pair snd).comp plus).pair fst.R
  else fst.L.pair ((fst.R.pair snd).comp plus)

theorem shift_val (z : Zed) (k : N) (up : Bool) :
    integer ((shift up).val (z,k))=if up then integer z + k.n else integer z - k.n := by
  cases up
  · change (z.1.n:ℤ) - (z.2.n+k.n:ℕ) = ((z.1.n:ℤ)-z.2.n)-k.n
    omega
  · change ((z.1.n+k.n:ℕ):ℤ)-z.2.n = ((z.1.n:ℤ)-z.2.n)+k.n
    omega

private abbrev Seed := (Zed × Zed) × ℕ

private def sample : Op Seed (List Zed) :=
  let index := snd.comp binary
  let here := fst.L.pair index
  let plusStep := here.comp (shift true)
  let minusStep := here.comp (shift false)
  let sublist (x : Op Seed Zed) := (x.pair (konst ([] : List Zed))).comp cons
  let up := choose ((fst.R.pair plusStep).comp zle) (konst []) (sublist plusStep)
  let down := choose ((minusStep.pair fst.R).comp zle) (konst []) (sublist minusStep)
  choose (fst.comp zle) up down

private theorem sample_val (z b : Zed) (i : ℕ) :
    (sample.val ((z,b),i)).map integer =
      if i < (integer b - integer z).natAbs then
        [if integer z ≤ integer b then integer z + i else integer z - i] else [] := by
  change (if zle.val (z,b) then
    if zle.val (b,(shift true).val (z,⟨i⟩)) then [] else [(shift true).val (z,⟨i⟩)]
    else if zle.val ((shift false).val (z,⟨i⟩),b) then [] else [(shift false).val (z,⟨i⟩)]).map integer=_
  simp only [zle_val,shift_val,decide_eq_true_eq,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> simp_all only [List.map_cons,List.map_nil,shift_val,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem initial {α : Type} (f : ℕ → α) (k n : ℕ) :
    (List.range n).flatMap (fun i=>if i<k then [f i] else []) = (List.range (min n k)).map f := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.flatMap_append,ih]
    by_cases h:n<k
    · rw [Nat.min_eq_left (by omega : n.succ≤k),Nat.min_eq_left (Nat.le_of_lt h),List.range_succ,List.map_append]
      simp [h]
    · rw [Nat.min_eq_right (by omega : k≤n.succ),Nat.min_eq_right (by omega : k≤n)]
      simp [h]

def axis : Op (ℕ × (Zed × Zed)) (List Zed) :=
  (snd.pair (fst.comp range)).comp sample.flatE

theorem axis_val (budget : ℕ) (z b : Zed) (h : (integer b - integer z).natAbs ≤ budget) :
    (axis.val (budget,(z,b))).map integer=BarOutline.axis (integer z) (integer b) := by
  change ((List.range budget).flatMap (fun i=>sample.val ((z,b),i))).map integer=_
  rw [List.map_flatMap]
  simp only [sample_val,initial,Nat.min_eq_right h,BarOutline.axis]

end MostLikelyDelaunay.MarkAxis
