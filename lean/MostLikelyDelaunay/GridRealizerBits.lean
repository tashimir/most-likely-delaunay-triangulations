-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRealizerDrawing
import MostLikelyDelaunay.PlaneLayoutFromGrid

namespace MostLikelyDelaunay.GridRealizer

open BitArithmeticWords RoutingInput PlaneLayoutGrid FaceCost

def power (w : ℕ) : ℕ → ℕ → Meter ℕ
  | 0, _ => ⟨1,2⟩
  | k+1, s =>
    let d := ripple true w s 1 1
    if d.val.2=0 then ⟨1,d.cost+4⟩
    else let r := power w k d.val.1
         ⟨4*r.val,r.cost+d.cost+8⟩

theorem power_correct (w : ℕ) (hw : 1<2^w) : ∀ k s, s≤k → s<2^w → (power w k s).val=4^s := by
  intro k; induction k with
  | zero =>
    intro s h _
    have hz : s=0 := by omega
    rw [hz]; rfl
  | succ k ih =>
    intro s h hword
    obtain ⟨carry,value⟩ := compare_sub w s 1 hword hw
    cases s with
    | zero =>
      have b := (ripple_digits true w 0 1 1 (by decide)).2
      have z : (ripple true w 0 1 1).val.2=0 := by omega
      simp [power,z]
    | succ s =>
      have c := carry.mpr (show 1≤s+1 by omega)
      have v := value (show 1≤s+1 by omega)
      simp only [power,c,one_ne_zero,ite_false,v,Nat.add_sub_cancel,ih s (by omega) (by omega),pow_succ]
      exact Nat.mul_comm ..

theorem power_cost (w : ℕ) : ∀ k s, (power w k s).cost≤2+k*(24*w+10) := by
  intro k; induction k with
  | zero => intro s; simp [power]
  | succ k ih =>
    intro s; rw [power]; split
    · simp only [ripple_cost]; nlinarith [Nat.zero_le (k*w)]
    · have := ih (ripple true w s 1 1).val.1; simp only [ripple_cost]; nlinarith

def word (n : ℕ) := 2*n+3

theorem size_word (n : ℕ) : 2*4^n < 2^word n := by
  rw [word,pow_add,show (2:ℕ)^(2*n)=4^n by rw [pow_mul]; rfl]
  norm_num; have := Nat.pow_pos (by decide : 0<4) (n:=n); omega

def coordinate (n i j : ℕ) : Meter ℕ :=
  let w := word n
  let a := power w n n
  let b := power w n i
  let c := power w n j
  let s := ripple false w a.val b.val 0
  let d := ripple true w s.val.1 c.val 1
  ⟨d.val.1,a.cost+b.cost+c.cost+s.cost+d.cost+8*w+10⟩

theorem coordinate_value {n i j : ℕ} (hi : i≤n) (hj : j≤n) :
    (coordinate n i j).val=4^n+4^i-4^j := by
  let w := word n
  have sw : 2*4^n<2^w := size_word n
  have hn : n<2^w := lt_of_le_of_lt (show n≤w by dsimp [w,word]; omega) Nat.lt_two_pow_self
  have one : 1<2^w := by have := Nat.pow_pos (by decide : 0<4) (n:=n); omega
  have pn := power_correct w one n n le_rfl hn
  have pi := power_correct w one n i hi (hi.trans_lt hn)
  have pj := power_correct w one n j hj (hj.trans_lt hn)
  have ia := Nat.pow_le_pow_right (by decide : 0<4) hi
  have ja := Nat.pow_le_pow_right (by decide : 0<4) hj
  have small : 4^n+4^i<2^w := by omega
  have sum := add_exact w (4^n) (4^i) small
  have diff := (compare_sub w (4^n+4^i) (4^j) small (by omega)).2 (by omega)
  change (ripple true w (ripple false w (power w n n).val (power w n i).val 0).val.1 (power w n j).val 1).val.1=_
  rw [pn,pi,pj,sum,diff]

theorem coordinate_cost (n i j : ℕ) : (coordinate n i j).cost≤500*(n+1)^2 := by
  have A := power_cost (word n) n n
  have B := power_cost (word n) n i
  have C := power_cost (word n) n j
  simp only [coordinate,ripple_cost,word] at *
  nlinarith [Nat.zero_le n, Nat.zero_le (n*n)]

abbrev RankRow := ℕ × ℕ × ℕ
def rankTable {g : Edges n m} (r : Ranks g) : List RankRow :=
  List.ofFn (fun v => ((r.rank 0 v).val,(r.rank 1 v).val,(r.rank 2 v).val))

def table (n : ℕ) : List RankRow → Meter (List (ℕ×ℕ))
  | [] => ⟨[],2⟩
  | v::xs =>
    let x := coordinate n v.1 v.2.2
    let y := coordinate n v.2.1 v.2.2
    let s := table n xs
    ⟨(x.val,y.val)::s.val,x.cost+y.cost+s.cost+10*(word n+1)⟩

theorem table_value (n : ℕ) (xs : List RankRow)
    (cap : ∀ v∈xs,v.1≤n ∧ v.2.1≤n ∧ v.2.2≤n) :
    (table n xs).val = xs.map (fun v => (4^n+4^v.1-4^v.2.2, 4^n+4^v.2.1-4^v.2.2)) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    obtain ⟨a,b,c⟩ := cap v List.mem_cons_self
    simp only [table,List.map_cons,coordinate_value a c,coordinate_value b c,
      ih (fun z hz => cap z (.tail _ hz))]

theorem table_cost (n : ℕ) (xs : List RankRow) : (table n xs).cost≤2+xs.length*(1100*(n+1)^2) := by
  induction xs with
  | nil => simp [table]
  | cons v xs ih =>
    have A := coordinate_cost n v.1 v.2.2
    have B := coordinate_cost n v.2.1 v.2.2
    simp only [table,List.length_cons,word]
    rw [Nat.add_mul,one_mul]
    nlinarith only [A,B,ih,Nat.zero_le n,Nat.zero_le (n*n)]

theorem construct {g : Edges n m} (r : Ranks g) (noLoop : ∀ e, (g e).1≠(g e).2)
    (simple : ∀ a b, a≠b → (g a≠g b ∧ g a≠(g b).swap)) :
    let output := table n (rankTable r)
    output.val=List.ofFn (fun v => (r.coord v 0,r.coord v 1)) ∧
      meetsOnlyAtEnds (r.drawing noLoop) ∧ output.cost≤2+n*(1100*(n+1)^2) := by
  have cap (v : RankRow) (h : v∈rankTable r) : v.1≤n ∧ v.2.1≤n ∧ v.2.2≤n := by
    obtain ⟨w,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨(r.rank 0 w).isLt.le,(r.rank 1 w).isLt.le,(r.rank 2 w).isLt.le⟩
  refine ⟨?_,r.plane noLoop simple,?_⟩
  · simpa [rankTable,List.map_ofFn,Function.comp_def,Ranks.coord,Ranks.lift] using table_value n (rankTable r) cap
  · simpa [rankTable] using table_cost n (rankTable r)

end MostLikelyDelaunay.GridRealizer
