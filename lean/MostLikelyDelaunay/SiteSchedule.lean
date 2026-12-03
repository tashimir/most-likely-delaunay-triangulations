-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SitePowers
import MostLikelyDelaunay.CounterTable
import MostLikelyDelaunay.LayoutFrameTools

namespace MostLikelyDelaunay.SiteSchedule
open WordMachine LayoutCode LayoutLists LayoutIndex LayoutFrameTools
open BinaryOps SiteFractions SitePowers Enumerated

variable {α β : Type} [Rep α] [Rep β]
def cart : Op (List α × List β) (List (α×β)) :=
  let one : Op (α × List β) (List (α×β)) := (var : Op (α×β) (α×β)).mapE
  (snd.pair fst).comp ((snd.pair fst).comp one).flatE

theorem cart_val (xs : List α) (ys : List β) : cart.val (xs,ys)=xs.product ys := rfl

private def mult (c : ℕ) : Op α ℕ → Op α ℕ
  | x => match c with | 0=>konst 0 | d+1=>(mult d x).add x
private theorem mult_val (c : ℕ) (x : Op α ℕ) (a : α) : (mult c x).val a=c*x.val a := by
  induction c with
  | zero=>simp [mult,konst]
  | succ d ih=>change (mult d x).val a+x.val a=_;rw [ih,Nat.succ_mul]

def prev : Op Entry Entry := fst.pair (snd.L.pair ((snd.R.pair (konst 1)).comp sub))
def small : Op Entry Bool :=
  let f:=prev.comp field
  let lhs := (f.L.L.pair (konst (N.mk 4))).comp BinaryMul.product
  branch ((f.R.pair lhs).comp leOp) (konst false) (konst true)

theorem prev_val (e : Entry) : prev.val e=(e.1,e.2.1,e.2.2-1) := rfl
theorem small_val (e : Entry) : small.val e=
    decide (FieldGrid.field (FieldGrid.dyadicStart (args e)) (e.2.2-1)<1/4) := by
  let v:=field.val (prev.val e)
  have ok : proper v := (field_value _).1
  have value : val v=FieldGrid.field (FieldGrid.dyadicStart (args e)) (e.2.2-1) := (field_value (prev.val e)).2
  have zero : v.1.2.n=0 := rfl
  have pos : (0:ℚ)<v.2.n := by exact_mod_cast Nat.pos_of_ne_zero ok
  rw [←value]
  change (if decide (v.2.n≤v.1.1.n*4) then false else true)=decide (val v<1/4)
  simp only [val,zero,Nat.cast_zero,sub_zero,decide_eq_true_eq]
  split <;> rename_i h
  · apply Eq.symm;apply decide_eq_false; rw [div_lt_div_iff₀ pos (by norm_num),one_mul]
    exact_mod_cast not_lt_of_ge h
  · apply Eq.symm;apply decide_eq_true; rw [div_lt_div_iff₀ pos (by norm_num),one_mul]
    exact_mod_cast lt_of_not_ge h

private def both (a b:Op α Bool) := branch a b (konst false)
def keep : Op Entry Bool :=
  let a:=( (konst 3).pair fst).comp le
  let b:=(fst.pair snd.L).comp le
  let c:=(snd.R.pair (mult 4 dep)).comp le
  let d:=Op.test injectNat snd.R (konst 0) (konst true) small
  both a (both b (both c d))

theorem keep_val (e : Entry) : keep.val e=decide (3≤e.1 ∧ e.1≤e.2.1 ∧ e.2.2≤4*(2*e.1+e.2.1) ∧
    (e.2.2=0 ∨ FieldGrid.field (FieldGrid.dyadicStart (2*e.1+e.2.1)) (e.2.2-1)<1/4)) := by
  simp only [keep,both,branch,Op.comp,Op.pair,fst,snd,konst,le,Op.test,mult_val,small_val,args,dep,Op.add,
    two_mul,decide_eq_true_eq]
  split_ifs <;> simp_all

private def sieve : Op Entry (List Entry) := branch keep ((var.pair (konst [])).comp cons) (konst [])
def enumerate : Op ℕ (List Entry) :=
  let r:=((var.add (konst 1)).comp range)
  let s:=(((mult 12 var).add (konst 1)).comp range)
  let candidates:=(r.pair ((r.pair s).comp cart)).comp cart
  ((konst (0:ℕ)).pair candidates).comp ((snd.comp sieve).flatE)

theorem entries (cap : ℕ) : enumerate.val cap=table cap := by
  let pred (e : Entry) := 3≤e.1 ∧ e.1≤e.2.1 ∧ e.2.2≤4*(2*e.1+e.2.1) ∧
    (e.2.2=0 ∨ FieldGrid.field (FieldGrid.dyadicStart (2*e.1+e.2.1)) (e.2.2-1)<1/4)
  have pick (xs : List Entry) : xs.flatMap sieve.val=xs.filter (fun e=>decide (pred e)) := by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>
      rw [List.flatMap_cons,ih,List.filter_cons]
      change (if keep.val x then [x] else [])++_=_
      rw [keep_val]
      change (if decide (pred x) then [x] else [])++_=if decide (pred x) then x::_ else _
      by_cases ok:pred x <;> simp [ok]
  unfold enumerate
  simp only [Op.comp,Op.pair,Op.add,konst,Op.flatE,snd,var,id_eq,range,mult_val,cart_val]
  exact pick _

abbrev Triple := Ratio × Ratio × Frac
def readTriple (x : Triple) : ℚ×ℚ×ℚ := (((x.1.1.n:ℚ)/x.1.2.n),((x.2.1.1.n:ℚ)/x.2.1.2.n),val x.2.2)
def values : Op Entry Triple := (fst.comp dyadic).pair ((snd.L.comp dyadic).pair field)
def schedule : Op ℕ (List Triple) := enumerate.comp (OpMap values)

theorem scales (cap : ℕ) :
    ((schedule.val cap).map readTriple)=CounterTable.scales cap := by
  change ((enumerate.val cap).map values.val).map readTriple=_
  rw [entries,CounterTable.scales_value,List.map_map]
  apply List.map_congr_left
  intro e _
  exact Prod.ext (dyadic_value e.1) (Prod.ext (dyadic_value e.2.1) (field_value e).2)

theorem physical (cap : ℕ) :
    ∃ ts : List Triple,(execute schedule.tm (enc cap) []).val=enc ts ∧ ts.map readTriple=CounterTable.scales cap :=
  ⟨schedule.val cap,schedule.run cap,scales cap⟩

end MostLikelyDelaunay.SiteSchedule
