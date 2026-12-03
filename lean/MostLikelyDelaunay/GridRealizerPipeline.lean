-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRealizerRankTape

namespace MostLikelyDelaunay.GridInsertion.Pipeline

open FaceCost FaceCost.Code BitArithmeticWords RankTape GridRealizer RoutingInput

abbrev Header := (ℚ×ℚ) × List ℚ

def labels (n : ℕ) := List.ofFn (fun i : Fin n => (i.val:ℚ))
def header (a b : Fin n) : Header := ((a.val,b.val),labels n)

def initial : Code Header Tape :=
  let x := ifC (eqQ sndC (right (left fstC))) (constC 1) (constC 0)
  let y := ifC (eqQ sndC (left (left fstC))) (constC 1) (constC 0)
  pair (constC 2) (mapWith sndC (pair sndC (pair x (pair y (constC 0)))))

theorem initial_eq (a b : Fin n) : initial.val (header a b)=tape (State.init a b) := by
  refine Prod.ext ?_ ?_
  · rfl
  change (List.ofFn _).map _ = List.ofFn _
  rw [List.map_ofFn]; apply congrArg List.ofFn; funext i
  change ((i.val:ℚ),(if decide ((i.val:ℚ)=b.val) then 1 else 0),
    (if decide ((i.val:ℚ)=a.val) then 1 else 0),(0:ℚ))=_
  simp only [row,State.init,decide_eq_true_eq,Nat.cast_inj,Fin.val_inj]
  split_ifs <;> norm_num

def extract (z : Row) : RankRow :=
  (z.2.1.num.natAbs,z.2.2.1.num.natAbs,z.2.2.2.num.natAbs)

def coords (n : ℕ) (h : Header) (instr : List Instr) : Meter (List (ℕ×ℕ)) :=
  let start := initial.val h
  let ranked := RankTape.run start instr
  let result := table n (ranked.val.2.map extract)
  ⟨result.val,initial.cost h+ranked.cost+8*(width ranked.val+1)+result.cost⟩

structure Transcript (g : Edges n m) where
  left : Fin n
  right : Fin n
  steps : List (Step (Fin n))
  neq : left≠right
  valid : (State.init left right).Legal steps
  coverage : ∀ v, (State.build (State.init left right) steps).seen v
  edges : ∀ e, (State.build (State.init left right) steps).edge (g e).1 (g e).2
  count : 2+steps.length≤n

namespace Transcript

def finish {g : Edges n m} (tr : Transcript g) := State.build (State.init tr.left tr.right) tr.steps

theorem correct {g : Edges n m} (tr : Transcript g) : tr.finish.Good ∧ tr.finish.time≤n := by
  obtain ⟨h,t⟩ := State.build_correct _ (State.base _ _ tr.neq) _ tr.valid
  exact ⟨h,(le_of_eq t).trans tr.count⟩

def ranks {g : Edges n m} (tr : Transcript g) := ranksOf g tr.finish tr.correct.1 tr.coverage tr.edges tr.correct.2

theorem extraction {g : Edges n m} (tr : Transcript g) :
    (tape tr.finish).2.map extract=rankTable tr.ranks := by
  change (List.ofFn _).map _ = List.ofFn _
  rw [List.map_ofFn]; apply congrArg List.ofFn; funext v
  simp [extract,row,ranks,ranksOf]

theorem coords_value {g : Edges n m} (tr : Transcript g) (loops : ∀ e, (g e).1≠(g e).2)
    (simple : ∀ a b, a≠b → g a≠g b ∧ g a≠(g b).swap) :
    (coords n (header tr.left tr.right) (tr.steps.map instruction)).val=
      List.ofFn (fun v => (tr.ranks.coord v 0,tr.ranks.coord v 1)) := by
  unfold coords; dsimp only
  rw [initial_eq,run_value]; change (table n ((tape tr.finish).2.map extract)).val=_
  rw [extraction]; exact (GridRealizer.construct tr.ranks loops simple).1

end Transcript

theorem header_width (a b : Fin n) : width (header a b) ≤ tapeBound n := by
  have l := listWidth_bound (labels n) (n+2) (by
    intro p hp; obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hp
    exact (nat_width _).trans (Nat.add_le_add_right v.isLt.le _))
  have al := nat_width a.val; have bl := nat_width b.val
  simp only [labels,List.length_ofFn] at l
  change width (a.val:ℚ)+width (b.val:ℚ)+1+width (List.ofFn (fun v : Fin n => (v.val:ℚ)))+1≤_
  unfold tapeBound; nlinarith only [l,al,bl,a.isLt,b.isLt,Nat.zero_le n,Nat.zero_le (n*n)]

theorem finishWidth {g : Edges n m} (tr : Transcript g) : width (tape tr.finish) ≤ tapeBound n := by
  let p : Step (Fin n) := ⟨tr.left,tr.left,tr.right⟩
  have low : low tr.finish := fun v => tr.correct.1.bound v (tr.coverage v)
  have w := input_width p low n le_rfl tr.correct.2
  change width (tape tr.finish)+width (instruction p)+1≤_ at w; omega

def tapePoly : P := .plus (.times (.k 20) (powP (.plus .var (.k 1)) 2)) (.k 20)

theorem tapePoly_at (n : ℕ) : tapePoly.atN n=tapeBound n := by simp [tapePoly,tapeBound,P.atN,powP_at]

def budget : P :=
  .plus (.plus (.comp initial.cap tapePoly)
    (.plus (.k 1) (.times .var (.plus (.comp advance.cap tapePoly) (.k 1)))))
    (.plus (.times (.k 8) (.plus tapePoly (.k 1)))
      (.plus (.k 2) (.times .var (.times (.k 1100) (powP (.plus .var (.k 1)) 2)))))

theorem coords_time {g : Edges n m} (tr : Transcript g) :
    (coords n (header tr.left tr.right) (tr.steps.map instruction)).cost≤budget.atN n := by
  have i := (initial.valid (header tr.left tr.right)).trans (initial.cap.monotone (header_width ..))
  have c := run_time (State.init tr.left tr.right) tr.steps n (low_init tr.left tr.right) le_rfl tr.count
  have c' := c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show tr.steps.length≤n by have := tr.count; omega)) 1)
  have f := finishWidth tr
  have t := table_cost n ((tape tr.finish).2.map extract)
  change (table n ((tape tr.finish).2.map extract)).cost≤2+((tape tr.finish).2.map extract).length*(1100*(n+1)^2) at t
  rw [List.length_map,show (tape tr.finish).2.length=n from List.length_ofFn] at t
  unfold coords; dsimp only; rw [initial_eq,run_value]
  change initial.cost (header tr.left tr.right)+(RankTape.run (tape (State.init tr.left tr.right)) (tr.steps.map instruction)).cost+8*(width (tape tr.finish)+1)+
    (table n ((tape tr.finish).2.map extract)).cost≤_
  unfold budget; simp only [P.atN,tapePoly_at,powP_at]
  omega

end MostLikelyDelaunay.GridInsertion.Pipeline
