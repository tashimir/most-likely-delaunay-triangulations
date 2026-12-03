-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.PlacementCostPolynomial
import MostLikelyDelaunay.BitArithmetic

namespace MostLikelyDelaunay.PlacementCostExpr

open RationalClearance BitArithmeticWords

def binaryOp : Op → BitArithmetic.Op
  | .plus => .add
  | .minus => .sub
  | .times => .mul
  | .divide => .div

theorem binaryOp_value (o : Op) (a b : ℚ) :
    BitArithmetic.value (binaryOp o) a b = o.value a b := by cases o <;> rfl

def opWidth (a b : ℚ) := max (bits a) (bits b)

theorem height_bits (q : ℚ) : height q ≤ 2^(bits q) := (Nat.lt_log2_self).le

theorem run_node (o : Op) (a b : ℚ) :
    (BitArithmetic.run (binaryOp o) (opWidth a b) a b).val=BitArithmetic.repr (o.value a b) ∧
    (BitArithmetic.run (binaryOp o) (opWidth a b) a b).cost ≤ tick (opWidth a b) := by
  have h₁ := (height_bits a).trans (Nat.pow_le_pow_right (by decide) (le_max_left (bits a) (bits b)))
  have h₂ := (height_bits b).trans (Nat.pow_le_pow_right (by decide) (le_max_right (bits a) (bits b)))
  have val := BitArithmetic.run_exact (binaryOp o) (opWidth a b) a b h₁ h₂
  rw [binaryOp_value] at val
  have cost := BitArithmetic.run_cost (binaryOp o) (opWidth a b) a b
  exact ⟨val,(Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans cost)⟩

def readReduced (p : ℤ × ℕ) (q : ℚ) (h : p = BitArithmetic.repr q) : ℚ where
  num := p.1
  den := p.2
  den_nz := h ▸ q.den_nz
  reduced := h ▸ q.reduced

theorem readReduced_exact (p : ℤ × ℕ) (q : ℚ) (h : p = BitArithmetic.repr q) :
    readReduced p q h = q := by subst p; rfl

def binaryEval : Expr → Meter ℚ
  | .atom q => ⟨q,tick (bits q)⟩
  | .binary o a b =>
    let x := binaryEval a
    let y := binaryEval b
    let r := BitArithmetic.run (binaryOp o) (opWidth x.val y.val) x.val y.val
    ⟨readReduced r.val (o.value x.val y.val) (run_node o x.val y.val).1,x.cost+y.cost+r.cost⟩

theorem binaryEval_spec (e : Expr) : (binaryEval e).val=val e ∧ (binaryEval e).cost ≤ work e := by
  induction e with
  | atom _ => exact ⟨rfl,le_rfl⟩
  | binary o a b ia ib =>
    obtain ⟨va,ca⟩ := ia
    obtain ⟨vb,cb⟩ := ib
    have c := (run_node o (val a) (val b)).2
    simp only [binaryEval,val,work,readReduced_exact,va,vb,true_and]
    exact Nat.add_le_add (Nat.add_le_add ca cb) c

theorem eq_node (a b : ℚ) :
    (BitArithmetic.equal (opWidth a b) a b).val=decide (a=b) ∧
    (BitArithmetic.equal (opWidth a b) a b).cost≤tick (opWidth a b) :=
  ⟨BitArithmetic.equal_exact _ _ _
    ((height_bits a).trans (Nat.pow_le_pow_right (by decide) (le_max_left (bits a) (bits b))))
    ((height_bits b).trans (Nat.pow_le_pow_right (by decide) (le_max_right (bits a) (bits b)))),
    BitArithmetic.equal_cost _ _ _⟩

theorem zero_node (a : ℚ) :
    (BitArithmetic.equal (bits a) a 0).val=decide (a=0) ∧
    (BitArithmetic.equal (bits a) a 0).cost≤tick (bits a) := by
  have z : height 0 ≤ 2^(bits a) := by change 1 ≤ 2^(bits a); exact Nat.one_le_two_pow
  exact ⟨BitArithmetic.equal_exact _ _ _ (height_bits a) z,BitArithmetic.equal_cost _ _ _⟩

end MostLikelyDelaunay.PlacementCostExpr

namespace MostLikelyDelaunay.PlacementCost

open GridCurves PlacementCostExpr BitArithmeticWords

def differentBinary (a b : Point) : Bool × ℕ :=
  let x := BitArithmetic.equal (opWidth a.1 b.1) a.1 b.1
  let y := BitArithmetic.equal (opWidth a.2 b.2) a.2 b.2
  (!(x.val && y.val),x.cost+y.cost+1)

theorem different_refines (a b : Point) :
    (differentBinary a b).1 = (different a b).1 ∧ (differentBinary a b).2 ≤ (different a b).2 := by
  obtain ⟨hx,wx⟩ := eq_node a.1 b.1
  obtain ⟨hy,wy⟩ := eq_node a.2 b.2
  constructor
  · simp only [differentBinary,hx,hy,different]
    by_cases h : a=b
    · subst b; simp
    · have d : ¬(a.1=b.1 ∧ a.2=b.2) := fun s => h (Prod.ext s.1 s.2)
      simp [h]
      by_cases hx : a.1=b.1
      · exact Or.inr (fun hy => d ⟨hx,hy⟩)
      · exact Or.inl hx
  · exact Nat.add_le_add_right (Nat.add_le_add wx wy) 1

def zeroBinary (e : Expr) : Bool × ℕ :=
  let v := binaryEval e
  let z := BitArithmetic.equal (bits v.val) v.val 0
  (z.val,v.cost+z.cost)

theorem zero_refines (e : Expr) :
    (zeroBinary e).1=decide (val e=0) ∧ (zeroBinary e).2≤work e+tick (bits (val e)) := by
  obtain ⟨v,c⟩ := binaryEval_spec e
  obtain ⟨z,w⟩ := zero_node (val e)
  simp only [zeroBinary,v,z,true_and]
  exact Nat.add_le_add c w

def lineBinary (a b x : Point) : Bool × ℕ :=
  let d := differentBinary a b
  let z := zeroBinary (ori a b x)
  (!d.1 || !z.1,d.2+z.2+2)

theorem line_refines (a b x : Point) :
    (lineBinary a b x).1=(lineTest a b x).1 ∧ (lineBinary a b x).2≤(lineTest a b x).2 := by
  obtain ⟨d,w⟩ := different_refines a b
  obtain ⟨z,t⟩ := zero_refines (ori a b x)
  constructor
  · simp only [lineBinary,d,z,different,lineTest]
    by_cases h : a=b <;> by_cases k : val (ori a b x)=0 <;> simp [h,k]
  · dsimp only [lineBinary,lineTest]
    omega

def circleBinary (a b c x : Point) : Bool × ℕ :=
  let t := zeroBinary (ori a b c)
  let u := zeroBinary (inc a b c x)
  (t.1 || !u.1,t.2+u.2+2)

theorem circle_refines (a b c x : Point) :
    (circleBinary a b c x).1=(circleTest a b c x).1 ∧
    (circleBinary a b c x).2≤(circleTest a b c x).2 := by
  obtain ⟨s,t⟩ := zero_refines (ori a b c)
  obtain ⟨y,w⟩ := zero_refines (inc a b c x)
  constructor
  · simp only [circleBinary,s,y,circleTest]
    by_cases h : val (ori a b c)=0 <;> by_cases k : val (inc a b c x)=0 <;> simp [h,k]
  · dsimp only [circleBinary,circleTest]
    omega

def Refines (a b : α × ℕ) := a.1=b.1 ∧ a.2≤b.2

theorem every_refines (f g : α → Bool × ℕ) (xs : List α) (h : ∀x, Refines (f x) (g x)) :
    Refines (every f xs) (every g xs) := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨v,c⟩ := h x
    obtain ⟨z,w⟩ := ih
    exact ⟨by simp only [every,v,z],Nat.add_le_add_right (Nat.add_le_add c w) 1⟩

def freshBinary (ps : List Point) (x : Point) : Bool × ℕ :=
  let unary := every (differentBinary x) ps
  let lines := every (fun a => every (fun b => lineBinary a b x) ps) ps
  let circles := every (fun a => every (fun b => every (fun c => circleBinary a b c x) ps) ps) ps
  (unary.1 && lines.1 && circles.1,unary.2+lines.2+circles.2+2)

theorem freshBinary_refines (ps : List Point) (x : Point) : Refines (freshBinary ps x) (fresh ps x) := by
  obtain ⟨u,t⟩ := every_refines _ _ ps (fun a => different_refines x a)
  obtain ⟨l,w⟩ := every_refines _ _ ps (fun a => every_refines _ _ ps (fun b => line_refines a b x))
  obtain ⟨c,s⟩ := every_refines _ _ ps (fun a => every_refines _ _ ps (fun b =>
    every_refines _ _ ps (fun z => circle_refines a b z x)))
  exact ⟨by simp only [freshBinary,fresh,u,l,c],Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add t w) s) 2⟩

def countBinary : List Point → ℕ × ℕ
  | [] => (0,1)
  | x::xs =>
    let d := every (differentBinary x) xs
    let r := countBinary xs
    (if d.1 then r.1+1 else r.1,d.2+r.2+tick (bits (r.1:ℚ))+1)

theorem countBinary_refines (ps : List Point) : Refines (countBinary ps) (distinctCount ps) := by
  induction ps with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨v,c⟩ := every_refines _ _ xs (fun y => different_refines x y)
    obtain ⟨z,w⟩ := ih
    constructor
    · simp only [countBinary,distinctCount,v,z]
    · simp only [countBinary,distinctCount,z]
      omega

theorem mapped_refines (f g : α → β × ℕ) (xs : List α) (h : ∀x, Refines (f x) (g x)) :
    Refines (mapped f xs) (mapped g xs) := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨v,c⟩ := h x
    obtain ⟨z,w⟩ := ih
    exact ⟨by simp only [mapped,v,z],Nat.add_le_add_right (Nat.add_le_add c w) 1⟩

def pointBinary (p : Point) (δ : ℚ) (k i j : ℕ) : Point × ℕ :=
  let x := binaryEval (grid p.1 δ k i)
  let y := binaryEval (grid p.2 δ k j)
  ((x.val,y.val),x.cost+y.cost+3*tick (bits ((k+1:ℕ):ℚ))+1)

theorem pointBinary_refines (p : Point) (δ : ℚ) (k i j : ℕ) :
    Refines (pointBinary p δ k i j) (gridPoint p δ k i j) := by
  obtain ⟨x,c⟩ := binaryEval_spec (grid p.1 δ k i)
  obtain ⟨y,w⟩ := binaryEval_spec (grid p.2 δ k j)
  exact ⟨by simp only [pointBinary,gridPoint,x,y],
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add c w) _) 1⟩

def gridBinary (p : Point) (δ : ℚ) (k : ℕ) : List Point × ℕ :=
  let ix := List.range k
  let rows := mapped (fun i => mapped (pointBinary p δ k i) ix) ix
  (rows.1.flatten,rows.2+(k+1)^2*tick (bits ((k+1:ℕ):ℚ))+1)

theorem gridBinary_refines (p : Point) (δ : ℚ) (k : ℕ) :
    Refines (gridBinary p δ k) (gridRows p δ k) := by
  obtain ⟨v,c⟩ := mapped_refines _ _ (List.range k) (fun i => mapped_refines _ _ (List.range k)
    (fun j => pointBinary_refines p δ k i j))
  exact ⟨congrArg List.flatten v,Nat.add_le_add_right (Nat.add_le_add_right c _) 1⟩

theorem first_refines (f g : α → Bool × ℕ) (xs : List α) (h : ∀x, Refines (f x) (g x)) :
    Refines (first f xs) (first g xs) := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨v,c⟩ := h x
    obtain ⟨z,w⟩ := ih
    cases eq : (g x).1
    · simp only [Refines,first,v,eq,Bool.false_eq_true,ite_false]
      exact ⟨z,Nat.add_le_add_right (Nat.add_le_add c w) 1⟩
    · simp only [Refines,first,v,eq,ite_true]
      exact ⟨True.intro,Nat.add_le_add_right c 1⟩

def selectBinary (ps : List Point) (p : Point) (δ : ℚ) : Point × ℕ :=
  let n := countBinary ps
  let k := n.1^3+1
  let xs := gridBinary p δ k
  let q := first (freshBinary ps) xs.1
  (q.1.getD p,n.2+xs.2+q.2+5*tick (bits ((k+1:ℕ):ℚ))+1)

theorem selectBinary_refines (ps : List Point) (p : Point) (δ : ℚ) :
    Refines (selectBinary ps p δ) (selectList ps p δ) := by
  obtain ⟨r,n⟩ := countBinary_refines ps
  let k := (distinctCount ps).1^3+1
  obtain ⟨s,xs⟩ := gridBinary_refines p δ k
  obtain ⟨q,control⟩ := first_refines _ _ (gridRows p δ k).1 (freshBinary_refines ps)
  simp only [Refines,selectBinary,selectList,r,←show k=(distinctCount ps).1^3+1 from rfl,s,q,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add n xs) control) _) 1

theorem selectBinary_spec (ps : List Point) (p : Point) (δ : ℚ) (B : ℕ)
    (hs : ∀x∈ps, RationalClearanceBits.pointBound x B)
    (hp : RationalClearanceBits.pointBound p B) (hd : RationalClearanceBits.bounded δ B) :
    (selectBinary ps p δ).1=GenericPlacement.select ps.toFinset p δ ∧
    (selectBinary ps p δ).2≤budget ps.length B :=
  ⟨(selectBinary_refines ps p δ).1.trans (selectList_value ps p δ),
   (selectBinary_refines ps p δ).2.trans (selectList_bound ps p δ B hs hp hd)⟩

end MostLikelyDelaunay.PlacementCost
