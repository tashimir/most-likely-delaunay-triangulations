-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BarOutline
import MostLikelyDelaunay.BitArithmeticSigned

namespace MostLikelyDelaunay.OutlineCost

open BarOutline BitArithmeticSigned BitArithmeticWords

def word (B : ℕ) := (4*B+8).log2+1
theorem fits (B : ℕ) : 4*B+8 < 2^(word B) := Nat.lt_log2_self

def emit (w : ℕ) (put : ℤ → Grid) (a : ℤ) (forward : Bool) : ℕ → ℕ → Meter (List Grid)
  | 0, _ => ⟨[],4⟩
  | n+1, i =>
    let step := plus w a (if forward then (i:ℤ) else -(i:ℤ))
    let counter := plus w (i:ℤ) 1
    let rest := emit w put a forward n counter.val.toNat
    ⟨put step.val::rest.val,step.cost+counter.cost+rest.cost+10*w+12⟩

theorem emit_cost (w : ℕ) (put : ℤ → Grid) (a : ℤ) (f : Bool) (n i : ℕ) :
    (emit w put a f n i).cost = 4+n*(166*w+50) := by
  induction n generalizing i with
  | zero => simp [emit]
  | succ n ih => simp only [emit,plus_cost,ih,Nat.succ_mul]; omega

theorem emit_exact {B n i : ℕ} (put : ℤ → Grid) {a : ℤ} (f : Bool)
    (ha : InRange B a) (bound : i+n≤2*B) :
    (emit (word B) put a f n i).val =
      (List.range' i n).map (fun (k : ℕ) => put (if f then a+(k:ℤ) else a-(k:ℤ))) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have cap := fits B
    obtain ⟨hl,hr⟩ := ha
    have hi : (i:ℤ).natAbs+(1:ℤ).natAbs<2^(word B) := by simp; omega
    have step : a.natAbs+(if f then (i:ℤ) else -(i:ℤ)).natAbs<2^(word B) := by
      cases f <;> simp <;> omega
    simp only [emit,plus_exact _ _ _ step,plus_exact _ _ _ hi, List.range'_succ,List.map_cons]
    rw [show ((i:ℤ)+1).toNat=i+1 by omega,ih (by omega)]
    cases f <;> simp [sub_eq_add_neg]

def runSegment (w : ℕ) (a b : Grid) : Meter (List Grid) :=
  let dx := plus w b.1 (-a.1)
  let dy := plus w b.2 (-a.2)
  let scan := if dx.val=0 then emit w (fun y => (a.1,y)) a.2 (decide (0≤dy.val)) dy.val.natAbs 0
              else emit w (fun x => (x,a.2)) a.1 (decide (0≤dx.val)) dx.val.natAbs 0
  ⟨scan.val,dx.cost+dy.cost+scan.cost+8*w+10⟩

theorem segment_correct {B : ℕ} {a b : Grid} (ha : InBox B a) (hb : InBox B b) :
    (runSegment (word B) a b).val=stroke a b ∧
    (runSegment (word B) a b).cost ≤ (2*B+1)*(166*word B+60) := by
  obtain ⟨x0,x1,y0,y1⟩ := ha
  obtain ⟨u0,u1,v0,v1⟩ := hb
  have cap := fits B
  have dx := plus_exact (word B) b.1 (-a.1) (by simp; omega)
  have dy := plus_exact (word B) b.2 (-a.2) (by simp; omega)
  simp only [runSegment,dx,dy,plus_cost,stroke,axis,List.range_eq_range',List.map_map]
  by_cases h : a.1=b.1
  · have z : b.1+-a.1=0 := by omega
    have fy : decide (0≤b.2+-a.2)=decide (a.2≤b.2) := by simp only [←sub_eq_add_neg,sub_nonneg]
    have count : (b.2+-a.2).natAbs≤2*B := by omega
    rw [ite_eq_left z,ite_eq_left h,fy]; simp only [emit_cost,sub_eq_add_neg]
    constructor
    · rw [emit_exact (i:=0) (n:=(b.2+-a.2).natAbs) _ _ ⟨y0,y1⟩ (by simpa using count)]
      by_cases ordered : a.2≤b.2 <;> simp [ordered,Function.comp_def,sub_eq_add_neg]
    · have := Nat.mul_le_mul_right (166*word B+50) count
      nlinarith only [this,Nat.zero_le B,Nat.zero_le (word B)]
  · have nz : b.1+-a.1≠0 := by omega
    have fx : decide (0≤b.1+-a.1)=decide (a.1≤b.1) := by simp only [←sub_eq_add_neg,sub_nonneg]
    have count : (b.1+-a.1).natAbs≤2*B := by omega
    rw [ite_eq_right nz,ite_eq_right h,fx]; simp only [emit_cost,sub_eq_add_neg]
    constructor
    · rw [emit_exact (i:=0) (n:=(b.1+-a.1).natAbs) _ _ ⟨x0,x1⟩ (by simpa using count)]
      by_cases ordered : a.1≤b.1 <;> simp [ordered,Function.comp_def,sub_eq_add_neg]
    · have := Nat.mul_le_mul_right (166*word B+50) count
      nlinarith only [this,Nat.zero_le B,Nat.zero_le (word B)]

def runTrace (w : ℕ) (last : Grid) : List Grid → Meter (List Grid)
  | [] => ⟨[],4⟩
  | p::ps =>
    let s := runSegment w p (ps.headD last)
    let r := runTrace w last ps
    ⟨s.val++r.val,s.cost+r.cost+s.val.length*(4*w+8)+8*w+12⟩

def sideBudget (B : ℕ) := (2*B+2)*(180*word B+100)

theorem trace_correct {B : ℕ} (last : Grid) (hl : InBox B last) (ps : List Grid)
    (box : ∀ p∈ps, InBox B p) :
    (runTrace (word B) last ps).val=trace last ps ∧
    (runTrace (word B) last ps).cost≤4+ps.length*sideBudget B := by
  induction ps with
  | nil => simp [runTrace,trace]
  | cons p ps ih =>
    have hp := box p (by simp)
    have ht (v) (hv : v∈ps) := box v (.tail _ hv)
    have head : InBox B (ps.headD last) := by cases ps with
      | nil => exact hl
      | cons q qs => exact ht q (by simp)
    obtain ⟨ev,ec⟩ := segment_correct hp head
    obtain ⟨rv,rc⟩ := ih ht
    have sizes := stroke_count hp head
    simp only [runTrace,trace,ev,rv,List.length_cons,Nat.succ_mul,true_and]
    have copies := Nat.mul_le_mul_right (4*word B+8) sizes
    unfold sideBudget at *; nlinarith only [ec,rc,copies,Nat.zero_le B,Nat.zero_le (word B),Nat.zero_le (B*word B)]

theorem boundary_correct {B : ℕ} {b : Bar} (hb : Bounded B b) (deg : b.down.length+b.up.length≤3) :
    (runTrace (word (B+20)) (start b) (corners b)).val=boundary b ∧
    (runTrace (word (B+20)) (start b) (corners b)).cost≤4+16*sideBudget (B+20) := by
  have first : start b∈corners b := by simp [start,corners]
  obtain ⟨ev,cost⟩ := trace_correct _ (corners_box hb first) _ (fun _ => corners_box hb)
  refine ⟨ev,cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)⟩
  rw [corners_count]; omega

end MostLikelyDelaunay.OutlineCost
