-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.BitArithmetic
import MostLikelyDelaunay.FaceCostLanguage

namespace MostLikelyDelaunay.OrthogonalVisibility

structure Bars (n m : ℕ) where
  left : Fin n → ℚ
  right : Fin n → ℚ
  level : Fin n → ℚ
  column : Fin m → ℚ
  low : Fin m → Fin n
  high : Fin m → Fin n

structure Clear {n m : ℕ} (D : Bars n m) : Prop where
  order : ∀ v, D.left v ≤ D.right v
  upwards : ∀ e, D.level (D.low e) < D.level (D.high e)
  lowerHits : ∀ e, D.left (D.low e) ≤ D.column e ∧ D.column e ≤ D.right (D.low e)
  upperHits : ∀ e, D.left (D.high e) ≤ D.column e ∧ D.column e ≤ D.right (D.high e)
  avoids : ∀ e v, v ≠ D.low e → v ≠ D.high e →
    D.level (D.low e) ≤ D.level v → D.level v ≤ D.level (D.high e) →
    D.right v < D.column e ∨ D.column e < D.left v

def rank (q : ℚ) : List ℚ → ℕ
  | [] => 0
  | a::as => (if a < q then 1 else 0) + rank q as

theorem rank_bound (q : ℚ) (xs : List ℚ) : rank q xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih => simp only [rank,List.length_cons]; split <;> omega

theorem rank_monotone {a b : ℚ} (h : a ≤ b) (xs : List ℚ) : rank a xs ≤ rank b xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [rank]; split <;> rename_i hx
    · simp only [lt_of_lt_of_le hx h, ↓reduceIte]; omega
    · split <;> omega

theorem rank_strict {a b : ℚ} (h : a < b) {xs : List ℚ} (mem : a ∈ xs) :
    rank a xs < rank b xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | inside
    · have tail := rank_monotone h.le xs
      simp only [rank,lt_irrefl,h,↓reduceIte]; omega
    · have tail := ih inside
      simp only [rank]; split <;> rename_i hx
      · simp only [lt_trans hx h,↓reduceIte]; omega
      · split <;> omega

def xs {n m : ℕ} (D : Bars n m) :=
  List.ofFn D.left ++ List.ofFn D.right ++ List.ofFn D.column

def ys {n m : ℕ} (D : Bars n m) := List.ofFn D.level

def xbase {n m : ℕ} (D : Bars n m) (q : ℚ) := (m+2)*rank q (xs D)
def ybase {n m : ℕ} (D : Bars n m) (q : ℚ) := (n+1)*rank q (ys D)

def left {n m : ℕ} (D : Bars n m) (v : Fin n) := 100*xbase D (D.left v)
def right {n m : ℕ} (D : Bars n m) (v : Fin n) := 100*(xbase D (D.right v)+m+1)
def level {n m : ℕ} (D : Bars n m) (v : Fin n) := 100*(ybase D (D.level v)+v.val)
def column {n m : ℕ} (D : Bars n m) (e : Fin m) := 100*(xbase D (D.column e)+e.val+1)

private theorem memXl {n m : ℕ} (D : Bars n m) (v : Fin n) : D.left v∈xs D := by
  simp [xs,List.mem_ofFn]
private theorem memXr {n m : ℕ} (D : Bars n m) (v : Fin n) : D.right v∈xs D := by
  simp [xs,List.mem_ofFn]
private theorem memXe {n m : ℕ} (D : Bars n m) (e : Fin m) : D.column e∈xs D := by
  simp [xs,List.mem_ofFn]
private theorem memY {n m : ℕ} (D : Bars n m) (v : Fin n) : D.level v∈ys D := by
  simp [ys,List.mem_ofFn]

private theorem mul_gap {a b k : ℕ} (h : a < b) : k*a+k ≤ k*b := by
  simpa only [Nat.mul_succ] using Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)

private theorem xgap {n m : ℕ} (D : Bars n m) {a b : ℚ} (ha : a∈xs D) (h : a<b) :
    xbase D a+(m+2) ≤ xbase D b := mul_gap (rank_strict h ha)

theorem level_before {n m : ℕ} (D : Bars n m) {u v : Fin n} (h : D.level u < D.level v) :
    level D u+100 ≤ level D v := by
  have hg := mul_gap (k:=n+1) (rank_strict h (memY D u))
  change ybase D (D.level u) + (n+1) ≤ ybase D (D.level v) at hg
  have := u.isLt
  unfold level; omega

theorem level_gap {n m : ℕ} (D : Bars n m) {u v : Fin n} (ne : u ≠ v) :
    level D u+100 ≤ level D v ∨ level D v+100 ≤ level D u := by
  rcases lt_trichotomy (D.level u) (D.level v) with h|h|h
  · exact Or.inl (level_before D h)
  · have e : u.val≠v.val := fun eq => ne (Fin.ext eq)
    simp only [level,h]; omega
  · exact Or.inr (level_before D h)

theorem column_gap {n m : ℕ} (D : Bars n m) {e f : Fin m} (ne : e≠f) :
    column D e+100 ≤ column D f ∨ column D f+100 ≤ column D e := by
  have before {a b : Fin m} (h : D.column a < D.column b) : column D a+100 ≤ column D b := by
    have := xgap D (memXe D a) h
    have := a.isLt
    unfold column; omega
  rcases lt_trichotomy (D.column e) (D.column f) with h|h|h
  · exact Or.inl (before h)
  · have hne : e.val≠f.val := fun eq => ne (Fin.ext eq)
    simp only [column,h]; omega
  · exact Or.inr (before h)

theorem hits {n m : ℕ} (D : Bars n m) (e : Fin m) (v : Fin n)
    (h : D.left v ≤ D.column e ∧ D.column e ≤ D.right v) :
    left D v+100 ≤ column D e ∧ column D e+100 ≤ right D v := by
  have mono {a b : ℚ} (hh : a≤b) : xbase D a≤xbase D b :=
    Nat.mul_le_mul_left _ (rank_monotone hh _)
  have := mono h.1
  have := mono h.2
  have := e.isLt
  unfold left column right; omega

theorem clearance {n m : ℕ} (D : Bars n m) (ok : Clear D) (e : Fin m) (v : Fin n)
    (h₁ : level D (D.low e)<level D v) (h₂ : level D v<level D (D.high e)) :
    right D v+100 ≤ column D e ∨ column D e+100 ≤ left D v := by
  have ordered {a b : Fin n} (lt : level D a < level D b) : D.level a ≤ D.level b := by
    by_contra! rev
    have := level_before D rev
    omega
  obtain a|b := ok.avoids e v (fun eq => by subst v; omega) (fun eq => by subst v; omega)
    (ordered h₁) (ordered h₂)
  · have := xgap D (memXr D v) a
    left; unfold right column; omega
  · have := xgap D (memXe D e) b
    have := e.isLt
    right; unfold left column; omega

def bound (n m : ℕ) := 100*((n+m+2)*(2*n+m+1)+n+m+2)

theorem coordinate_bound {n m : ℕ} (D : Bars n m) :
    (∀ v, left D v ≤ bound n m ∧ right D v ≤ bound n m ∧ level D v ≤ bound n m) ∧
      ∀ e, column D e ≤ bound n m := by
  have x (q : ℚ) : xbase D q ≤ (n+m+2)*(2*n+m+1) := by
    have r := rank_bound q (xs D)
    rw [show (xs D).length=n+n+m by simp [xs,Nat.add_assoc]] at r
    exact Nat.mul_le_mul (by omega) (by omega)
  have y (q : ℚ) : ybase D q ≤ (n+m+2)*(2*n+m+1) := by
    have r := rank_bound q (ys D)
    rw [show (ys D).length=n by simp [ys]] at r
    exact Nat.mul_le_mul (by omega) (by omega)
  unfold bound
  constructor
  · intro v
    have := x (D.left v); have := x (D.right v); have := y (D.level v); have := v.isLt
    unfold left right level; omega
  · intro e; have := x (D.column e); have := e.isLt
    unfold column; omega

end MostLikelyDelaunay.OrthogonalVisibility
