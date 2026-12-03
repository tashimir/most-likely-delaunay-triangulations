-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RoutePreparationWords

namespace MostLikelyDelaunay.RoutePreparation

open BarOutline BitArithmeticWords BitArithmeticSigned

def lines (w : ℕ) (up : Bool) (y : ℤ) : List Arm → Meter (List Grid)
  | [] => ⟨[],2⟩
  | a::as =>
    let z := plus w a.2 (if up then 0 else 2)
    let x := plus w a.1 (if up then -20 else 20)
    let rest := lines w up y as
    ⟨(a.1,y)::(a.1,z.val)::(x.val,z.val)::(x.val,y)::rest.val,
      z.cost+x.cost+rest.cost+24*w+26⟩

theorem lines_cost (w : ℕ) (up : Bool) (y : ℤ) (as : List Arm) :
    (lines w up y as).cost=2+as.length*(180*w+64) := by
  induction as with
  | nil => simp [lines]
  | cons a as ih => simp only [lines,plus_cost,ih,List.length_cons,Nat.succ_mul]; omega

theorem lines_exact {B h} (up : Bool) (as : List Arm) (box : ∀ a∈as, InBox B a) :
    (lines (W B) up (if up then h+10 else h-10) as).val=as.flatMap (detour up h) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨x,X,y,Y⟩ := box a (.head _)
    have smallX : InRange B a.1 := ⟨x,X⟩
    have smallY : InRange B a.2 := ⟨y,Y⟩
    have rest := ih (fun z hz => box z (.tail _ hz))
    cases up
    · simp only [Bool.false_eq_true,↓reduceIte] at rest
      simp [lines,detour,exact_shift smallX (d:=20) (by decide),exact_shift smallY (d:=2) (by decide),rest]
    · simp only [↓reduceIte] at rest
      simp [lines,detour,exact_shift smallX (d:= -20) (by decide),exact_shift smallY (d:=0) (by decide),
        rest,sub_eq_add_neg]

def cornersM (w : ℕ) (b : Bar) : Meter (Grid×List Grid) :=
  let l := plus w b.left (-10)
  let r := plus w b.right 10
  let bot := plus w b.level (-10)
  let top := plus w b.level 10
  let down := lines w false bot.val b.down
  let up := lines w true top.val b.up
  let first := (l.val,bot.val)
  ⟨(first,first::(down.val++((r.val,bot.val)::(r.val,top.val)::(up.val++[(l.val,top.val)])))),
    l.cost+r.cost+bot.cost+top.cost+down.cost+up.cost+
    (4*(b.down.length+b.up.length)+8)*(4*w+8)⟩

theorem corners_exact {B : ℕ} {b : Bar} (hb : Bounded B b) :
    (cornersM (W B) b).val=(start b,corners b) := by
  obtain ⟨l,r,h,down,up⟩ := hb
  have dd := lines_exact (h:=b.level) false b.down down
  have uu := lines_exact (h:=b.level) true b.up up
  simp only [Bool.false_eq_true,↓reduceIte,sub_eq_add_neg] at dd uu
  simp only [cornersM,exact_shift l (d:= -10) (by decide),exact_shift r (d:=10) (by decide),
    exact_shift h (d:= -10) (by decide),exact_shift h (d:=10) (by decide),dd,uu,
    start,corners,sub_eq_add_neg,List.append_assoc,List.cons_append,List.nil_append]

theorem corners_cost (w : ℕ) (b : Bar) (small : b.down.length+b.up.length≤3) :
    (cornersM w b).cost ≤ 1000*w+500 := by
  simp only [cornersM,plus_cost,lines_cost]
  have h1 := Nat.mul_le_mul_right (180*w+64) small
  have h2 := Nat.mul_le_mul_right (4*w+8) (show 4*(b.down.length+b.up.length)+8≤20 by omega)
  rw [Nat.add_mul] at h1
  omega

end MostLikelyDelaunay.RoutePreparation
