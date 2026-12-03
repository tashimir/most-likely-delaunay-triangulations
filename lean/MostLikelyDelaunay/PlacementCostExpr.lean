-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.RationalClearanceGridBits
import Mathlib.Data.Nat.Log

namespace MostLikelyDelaunay.PlacementCostExpr

open RationalClearance RationalClearanceBits GridCurves

def tick (B : ℕ) := 1000000*(B+2)^4

def bits (x : ℚ) := (height x).log2+1

theorem bits_le {x : ℚ} {B : ℕ} (h : bounded x B) : bits x ≤ B+1 := by
  have hpos : 0 < height x := lt_of_lt_of_le x.pos (le_max_right _ _)
  have le : (height x).log2 ≤ B := by
    by_contra! neg
    have t := Nat.pow_le_pow_right (by decide : 0<2) neg
    have b := (Nat.log2_self_le hpos.ne').trans h
    have strict := Nat.pow_lt_pow_right (by decide : 1<2) neg
    omega
  exact Nat.add_le_add_right le 1

theorem tick_mono {a b : ℕ} (h : a ≤ b) : tick a ≤ tick b := by
  unfold tick; gcongr

inductive Op where | plus | minus | times | divide

def Op.value : Op → ℚ → ℚ → ℚ
  | .plus => (·+·)
  | .minus => (·-·)
  | .times => (·*·)
  | .divide => (·/·)

theorem Op.safe (op : Op) {a b : ℚ} {A B : ℕ} (ha : bounded a A) (hb : bounded b B) :
    bounded (op.value a b) (A+B+1) := by
  have extra {q : ℚ} (h : bounded q (A+B)) : bounded q (A+B+1) :=
    h.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ _))
  cases op
  · exact RationalClearanceBits.plus ha hb
  · exact RationalClearanceBits.minus ha hb
  · exact extra (times_bound ha hb)
  · exact extra (RationalClearanceBits.divide ha hb)

inductive Expr where
  | atom (q : ℚ)
  | binary (op : Op) (a b : Expr)

def val : Expr → ℚ
  | .atom x => x
  | .binary op a b => op.value (val a) (val b)

def work : Expr → ℕ
  | .atom q => tick (bits q)
  | .binary _ a b => work a + work b + tick (max (bits (val a)) (bits (val b)))

def nodes : Expr → ℕ
  | .atom _ => 1
  | .binary _ a b => nodes a + nodes b + 1

def boundedLeaves (B : ℕ) : Expr → Prop
  | .atom x => bounded x B
  | .binary _ a b => boundedLeaves B a ∧ boundedLeaves B b

theorem safe (e : Expr) {B : ℕ} (h : boundedLeaves B e) :
    bounded (val e) (nodes e*(B+1)) ∧ work e ≤ nodes e*tick (nodes e*(B+1)+1) := by
  induction e with
  | atom q =>
    have hh := bits_le h
    simp only [nodes,work,val,one_mul]
    exact ⟨h.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ _)),tick_mono (by omega)⟩
  | binary op a b ia ib =>
    obtain ⟨ha,ca⟩ := ia h.1
    obtain ⟨hb,cb⟩ := ib h.2
    let A := nodes a*(B+1)
    let D := nodes b*(B+1)
    let W := (nodes a+nodes b+1)*(B+1)
    have w : W=A+D+(B+1) := by dsimp [W,A,D]; ring
    have aBw : A≤W := by omega
    have dBw : D≤W := by omega
    have hOp := op.safe ha hb
    refine ⟨hOp.trans (Nat.pow_le_pow_right (by decide : 0<2) (show A+D+1≤W by omega)),?_⟩
    have c₁ := ca.trans (Nat.mul_le_mul_left _ (tick_mono (Nat.add_le_add_right aBw 1)))
    have c₂ := cb.trans (Nat.mul_le_mul_left _ (tick_mono (Nat.add_le_add_right dBw 1)))
    have c₃ : tick (max (bits (val a)) (bits (val b))) ≤ tick (W+1) := by
      apply tick_mono; exact max_le ((bits_le ha).trans (Nat.add_le_add_right aBw 1))
        ((bits_le hb).trans (Nat.add_le_add_right dBw 1))
    dsimp only [work,nodes]
    change _ ≤ (nodes a+nodes b+1)*tick (W+1)
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    omega

def ori (a b c : Point) : Expr := .binary .minus
  (.binary .times (.binary .minus (.atom b.1) (.atom a.1)) (.binary .minus (.atom c.2) (.atom a.2)))
  (.binary .times (.binary .minus (.atom b.2) (.atom a.2)) (.binary .minus (.atom c.1) (.atom a.1)))

def norm (a : Point) : Expr := .binary .plus
  (.binary .times (.atom a.1) (.atom a.1)) (.binary .times (.atom a.2) (.atom a.2))

def inc (a b c x : Point) : Expr :=
  .binary .minus (.binary .plus (.binary .minus
    (.binary .times (norm a) (ori b c x)) (.binary .times (norm b) (ori a c x)))
    (.binary .times (norm c) (ori a b x))) (.binary .times (norm x) (ori a b c))

def grid (a δ : ℚ) (k i : ℕ) : Expr := .binary .plus (.atom a)
  (.binary .divide (.binary .times (.atom δ) (.atom ((i+1:ℕ):ℚ))) (.atom ((k+1:ℕ):ℚ)))

theorem ori_value (a b c : Point) : val (ori a b c) = orient a b c := rfl
theorem inc_value (a b c x : Point) : val (inc a b c x) = incircle a b c x := by
  simp [inc,val,Op.value,norm,ori,incircle,orient,normSq,pow_two]

theorem grid_value (a δ : ℚ) (k i : ℕ) : val (grid a δ k i) = InsertionBox.coord a δ k i := by
  simp [grid,val,Op.value,InsertionBox.coord]

theorem ori_safe {B : ℕ} {a b c : Point} (ha : pointBound a B) (hb : pointBound b B) (hc : pointBound c B) :
    boundedLeaves B (ori a b c) := by
  simp only [ori,boundedLeaves]; exact ⟨⟨⟨hb.1,ha.1⟩,hc.2,ha.2⟩,⟨hb.2,ha.2⟩,hc.1,ha.1⟩

theorem inc_safe {B : ℕ} {a b c x : Point} (ha : pointBound a B) (hb : pointBound b B)
    (hc : pointBound c B) (hx : pointBound x B) : boundedLeaves B (inc a b c x) := by
  have ns {p : Point} (hp : pointBound p B) : boundedLeaves B (norm p) :=
    ⟨⟨hp.1,hp.1⟩,hp.2,hp.2⟩
  exact ⟨⟨⟨⟨ns ha,ori_safe hb hc hx⟩,ns hb,ori_safe ha hc hx⟩,ns hc,ori_safe ha hb hx⟩,
    ns hx,ori_safe ha hb hc⟩

theorem nat_bounded {n B : ℕ} (le : n ≤ 2^B) : bounded (n:ℚ) B := by
  simpa only [bounded,height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,max_le_iff]
    using And.intro le (Nat.one_le_pow B 2 (by decide))

end MostLikelyDelaunay.PlacementCostExpr
