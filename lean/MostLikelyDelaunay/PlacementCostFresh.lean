-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.PlacementCostLoops

namespace MostLikelyDelaunay.PlacementCost

open GridCurves PlacementCostExpr RationalClearanceBits

def lineTest (a b x : Point) : Bool × ℕ :=
  let v := ori a b x
  (decide (a≠b → val v ≠ 0),(different a b).2+work v+tick (bits (val v))+2)

def circleTest (a b c x : Point) : Bool × ℕ :=
  let t := ori a b c
  let u := inc a b c x
  (decide (val t ≠ 0 → val u ≠ 0),
   work t+work u+tick (bits (val t))+tick (bits (val u))+2)

def atomBudget (B : ℕ) := 200*(tick (100*(B+1)+1)+1)

theorem expr_cost {e : Expr} {B : ℕ} (h : boundedLeaves B e) (s : nodes e ≤ 100) :
    work e ≤ nodes e*tick (100*(B+1)+1) ∧ tick (bits (val e)) ≤ tick (100*(B+1)+1) := by
  obtain ⟨v,w⟩ := safe e h
  have grow := Nat.add_le_add_right (Nat.mul_le_mul_right (B+1) s) 1
  exact ⟨w.trans (Nat.mul_le_mul_left _ (tick_mono grow)),tick_mono ((bits_le v).trans grow)⟩

theorem neq_atom {a b : Point} {B : ℕ} (ha : pointBound a B) (hb : pointBound b B) :
    (different a b).2 ≤ atomBudget B := by
  have u := different_bound ha hb
  have q := tick_mono (show B+1 ≤ 100*(B+1)+1 by omega)
  dsimp only [neqBudget,atomBudget] at u ⊢
  omega

theorem line_bound {a b x : Point} {B : ℕ} (ha : pointBound a B) (hb : pointBound b B)
    (hx : pointBound x B) : (lineTest a b x).2 ≤ atomBudget B := by
  obtain ⟨w,t⟩ := expr_cost (ori_safe ha hb hx) (show nodes (ori a b x) ≤ 100 by change 15 ≤ 100; decide)
  have n : nodes (ori a b x) = 15 := rfl
  rw [n] at w
  have u := different_bound ha hb
  have q := tick_mono (show B+1 ≤ 100*(B+1)+1 by omega)
  dsimp only [neqBudget,atomBudget,lineTest] at u ⊢
  omega

theorem circle_bound {a b c x : Point} {B : ℕ} (ha : pointBound a B) (hb : pointBound b B)
    (hc : pointBound c B) (hx : pointBound x B) : (circleTest a b c x).2 ≤ atomBudget B := by
  obtain ⟨u,s⟩ := expr_cost (ori_safe ha hb hc) (show nodes (ori a b c) ≤ 100 by change 15 ≤ 100; decide)
  obtain ⟨v,t⟩ := expr_cost (inc_safe ha hb hc hx) (show nodes (inc a b c x) ≤ 100 by change 95 ≤ 100; decide)
  have n : nodes (ori a b c) = 15 := rfl
  have k : nodes (inc a b c x) = 95 := rfl
  rw [n] at u
  rw [k] at v
  dsimp only [atomBudget,circleTest]
  omega

def fresh (ps : List Point) (x : Point) : Bool × ℕ :=
  let unary := every (different x) ps
  let lines := every (fun a => every (fun b => lineTest a b x) ps) ps
  let circles := every (fun a => every (fun b => every (fun c => circleTest a b c x) ps) ps) ps
  (unary.1 && lines.1 && circles.1,unary.2+lines.2+circles.2+2)

theorem fresh_true (ps : List Point) (x : Point) : (fresh ps x).1=true ↔
    RationalGridInsertion.Fresh ps.toFinset x := by
  simp only [fresh,Bool.and_eq_true,every_true,different,lineTest,circleTest,
    decide_eq_true_eq,ori_value,inc_value,RationalGridInsertion.Fresh,List.mem_toFinset]
  have hu : (∀ y∈ps, x ≠ y) ↔ x∉ps :=
    ⟨fun h m => h x m rfl, fun h y m eq => h (eq ▸ m)⟩
  rw [hu]; constructor
  · rintro ⟨⟨hn,hl⟩,hc⟩; exact ⟨hn,fun a ha b hb => of_decide_eq_true (hl a ha b hb),hc⟩
  · rintro ⟨hn,hl,hc⟩; exact ⟨⟨hn,fun a ha b hb => decide_eq_true (hl a ha b hb)⟩,hc⟩

def freshBudget (n B : ℕ) :=
  let t := atomBudget B
  scan n t+scan n (scan n t)+scan n (scan n (scan n t))+2

theorem fresh_bound (ps : List Point) {x : Point} {B : ℕ} (hx : pointBound x B)
    (h : ∀ y∈ps, pointBound y B) : (fresh ps x).2 ≤ freshBudget ps.length B := by
  have t := every_bound (different x) ps _ (fun y hy => neq_atom hx (h y hy))
  have l := every_bound _ ps _ (fun a ha => every_bound _ ps _ (fun b hb =>
    line_bound (h a ha) (h b hb) hx))
  have c := every_bound _ ps _ (fun a ha => every_bound _ ps _ (fun b hb =>
    every_bound _ ps _ (fun z hz => circle_bound (h a ha) (h b hb) (h z hz) hx)))
  unfold fresh freshBudget
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add t l) c) 2

end MostLikelyDelaunay.PlacementCost
