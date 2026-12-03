-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.PolygonBoxBits

namespace MostLikelyDelaunay.FaceCost

open RationalClearance RationalClearanceBits

inductive P where
  | var
  | k (c : ℕ)
  | plus (a b : P)
  | times (a b : P)
  | comp (a b : P)
deriving Inhabited

def P.atN : P → ℕ → ℕ
  | .var, n => n
  | .k c, _ => c
  | .plus a b, n => a.atN n + b.atN n
  | .times a b, n => a.atN n * b.atN n
  | .comp a b, n => a.atN (b.atN n)

theorem P.monotone (p : P) : Monotone p.atN := by
  induction p with
  | var => exact monotone_id
  | k => exact monotone_const
  | plus a b ha hb => exact fun _ _ h => Nat.add_le_add (ha h) (hb h)
  | times a b ha hb => exact fun _ _ h => Nat.mul_le_mul (ha h) (hb h)
  | comp a b ha hb => exact ha.comp hb

theorem P.power (p : P) : ∃ c d : ℕ, ∀ n, p.atN n ≤ c*(n+1)^d := by
  induction p with
  | var => exact ⟨1,1,by simp [atN]⟩
  | k c => exact ⟨c,0,by simp [atN]⟩
  | plus a b ha hb =>
    obtain ⟨c,d,h⟩ := ha
    obtain ⟨e,f,g⟩ := hb
    refine ⟨c+e,max d f,fun n => ?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add ((h n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..))))
      ((g n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..))))
  | times a b ha hb =>
    obtain ⟨c,d,h⟩ := ha
    obtain ⟨e,f,g⟩ := hb
    refine ⟨c*e,d+f,fun n => ?_⟩
    exact (Nat.mul_le_mul (h n) (g n)).trans_eq (by rw [pow_add]; ring)
  | comp a b ha hb =>
    obtain ⟨c,d,h⟩ := ha
    obtain ⟨e,f,g⟩ := hb
    refine ⟨c*(e+1)^d,f*d,fun n => ?_⟩
    have pos : 1 ≤ (n+1)^f := Nat.one_le_pow _ _ (by omega)
    have arg : b.atN n + 1 ≤ (e+1)*(n+1)^f := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add (g n) pos
    exact (h _).trans ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left arg d)).trans_eq
      (by rw [mul_pow,pow_mul]; ring))

class Width (α : Type) where
  width : α → ℕ
export Width (width)

instance : Width ℚ := ⟨fun q => (height q).log2+1⟩
instance : Width Bool := ⟨fun _ => 1⟩
instance [Width α] [Width β] : Width (α × β) := ⟨fun p => width p.1 + width p.2 + 1⟩
instance [Width α] : Width (Option α) := ⟨fun o => o.elim 1 (fun a => width a + 1)⟩
def listWidth [Width α] : List α → ℕ
  | [] => 1
  | x :: xs => width x + 1 + listWidth xs
instance [Width α] : Width (List α) := ⟨listWidth⟩

theorem width_le_of_mem [Width α] {x : α} {xs : List α} (h : x∈xs) : width x ≤ width xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    change _ ≤ width y+1+width ys
    rcases List.mem_cons.mp h with rfl | hy
    · omega
    · have := ih hy; omega

theorem length_le_width [Width α] (xs : List α) : xs.length ≤ width xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih => change ys.length+1 ≤ width y+1+width ys; omega

theorem listWidth_bound [Width α] (xs : List α) (B : ℕ) (h : ∀ x ∈ xs, width x ≤ B) :
    width xs ≤ xs.length*(B+1)+1 := by
  induction xs with
  | nil => simp [width,listWidth]
  | cons x xs ih =>
    change width x+1+width xs ≤ (xs.length+1)*(B+1)+1
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    rw [Nat.add_mul,one_mul]; omega

theorem ratBound (q : ℚ) : bounded q (width q) := Nat.lt_log2_self.le
theorem widthBound {q : ℚ} {B : ℕ} (h : bounded q B) : width q ≤ B+1 := by
  change (height q).log2+1 ≤ B+1
  have high : height q < 2^(B+1) := by
    have pos : 0 < (2:ℕ)^B := by positivity
    unfold bounded at h; rw [pow_succ]; omega
  by_cases z : height q = 0
  · simp [z]
  · have := (Nat.log2_lt z).mpr high; omega

structure Code (α β : Type) [Width α] [Width β] where
  val : α → β
  cost : α → ℕ
  cap : P
  valid : ∀ x, width (val x)+cost x ≤ cap.atN (width x)

namespace Code
variable {α β γ δ : Type} [Width α] [Width β] [Width γ] [Width δ]

def idC : Code α α := ⟨id,width,.times (.k 2) .var,fun x => by simp [P.atN,two_mul]⟩
def constC (c : β) : Code α β :=
  ⟨fun _ => c,fun _ => width c+1,.k (2*width c+1),fun _ => by simp [P.atN]; omega⟩
def compose (f : Code β γ) (g : Code α β) : Code α γ :=
  ⟨fun x => f.val (g.val x),fun x => g.cost x+f.cost (g.val x)+1,
   .plus (.comp f.cap g.cap) (.plus g.cap (.k 1)),fun x => by
     have h := g.valid x
     have h' := (f.valid (g.val x)).trans (f.cap.monotone (show width (g.val x) ≤ g.cap.atN (width x) by omega))
     change _ ≤ f.cap.atN (g.cap.atN (width x))+(g.cap.atN (width x)+1)
     omega⟩

def pair (f : Code α β) (g : Code α γ) : Code α (β × γ) :=
  ⟨fun x => (f.val x,g.val x),fun x => f.cost x+g.cost x+1,
   .plus (.plus f.cap g.cap) (.k 2),fun x => by
    have := f.valid x; have := g.valid x
    change width (f.val x)+width (g.val x)+1+_ ≤ f.cap.atN _+g.cap.atN _+2
    omega⟩

def fstC : Code (α × β) α := ⟨Prod.fst,fun x => width x,.times (.k 2) .var,fun x => by
  change _ ≤ 2*(width x.1+width x.2+1); change width x.1+(width x.1+width x.2+1) ≤ _; omega⟩
def sndC : Code (α × β) β := ⟨Prod.snd,fun x => width x,.times (.k 2) .var,fun x => by
  change width x.2+(width x.1+width x.2+1) ≤ 2*(width x.1+width x.2+1); omega⟩

def left (f : Code α (β × γ)) : Code α β := compose fstC f
def right (f : Code α (β × γ)) : Code α γ := compose sndC f

def mapCost (f : Code (α × β) γ) (e : α) : List β → ℕ
  | [] => 1
  | b :: bs => f.cost (e,b) + width (e,b) + 2 + mapCost f e bs

def mapC (f : Code (α × β) γ) : Code (α × List β) (List γ) where
  val x := x.2.map (fun b => f.val (x.1,b))
  cost x := mapCost f x.1 x.2
  cap := .plus (.times .var (.plus (.plus f.cap .var) (.k 3))) (.k 2)
  valid x := by
    let N := width x
    have per (b) (hb : b∈x.2) : width (x.1,b) ≤ N := by
      change width x.1+width b+1 ≤ width x.1+width x.2+1
      have := width_le_of_mem hb; omega
    have bound (ys : List β) (h : ∀ b ∈ ys, width (x.1,b) ≤ N) :
        width (ys.map (fun b => f.val (x.1,b)))+mapCost f x.1 ys ≤ ys.length*(f.cap.atN N+N+3)+2 := by
      induction ys with
      | nil => simp [mapCost,width,listWidth]
      | cons y ys ih =>
        have z := h y (by simp)
        have z' := (f.valid (x.1,y)).trans (f.cap.monotone z)
        have rest := ih (fun b hb => h b (by simp [hb]))
        change width (f.val (x.1,y))+1+width (ys.map (fun b => f.val (x.1,b)))+(f.cost (x.1,y)+width (x.1,y)+2+mapCost f x.1 ys) ≤
          (ys.length+1)*(f.cap.atN N+N+3)+2
        rw [Nat.add_mul,one_mul]; omega
    have len : x.2.length ≤ N := (length_le_width x.2).trans (by change _ ≤ width x.1+width x.2+1; omega)
    exact (bound x.2 per).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 2)

def mapWith (xs : Code α (List β)) (f : Code (α × β) γ) : Code α (List γ) :=
  compose (mapC f) (pair idC xs)

end Code
end MostLikelyDelaunay.FaceCost
