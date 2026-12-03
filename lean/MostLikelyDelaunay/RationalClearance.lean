-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.CompletionBoxes
import Mathlib.Data.Rat.Lemmas

namespace MostLikelyDelaunay.RationalClearance

open GridCurves

inductive Constraint where
  | leftOf (a b : Point)
  | insideDisk (c : Point) (squaredRadius : ℚ)
  | outsideDisk (c : Point) (squaredRadius : ℚ)
  deriving DecidableEq

def distSq (c x : Point) := (x.1-c.1)^2 + (x.2-c.2)^2

def value : Constraint → Point → ℚ
  | .leftOf a b, x => orient a b x
  | .insideDisk c s, x => s-distSq c x
  | .outsideDisk c s, x => distSq c x-s

def data : Constraint → List ℚ
  | .leftOf a b => [a.1,a.2,b.1,b.2]
  | .insideDisk c s | .outsideDisk c s => [c.1,c.2,s]

def height (q : ℚ) : ℕ := max q.num.natAbs q.den

def maxHeight : List ℚ → ℕ
  | [] => 1
  | q::qs => max (height q) (maxHeight qs)

def inputs (p : Point) (cs : List Constraint) := p.1 :: p.2 :: cs.flatMap data

private theorem maxHeight_pos (qs : List ℚ) : 0 < maxHeight qs := by
  induction qs with
  | nil => decide
  | cons _ _ ih => exact ih.trans_le (le_max_right ..)

private theorem member_height (q : ℚ) (qs : List ℚ) (mem : q ∈ qs) : height q ≤ maxHeight qs := by
  induction qs with
  | nil => simp at mem
  | cons a qs ih =>
    rcases List.mem_cons.mp mem with rfl | hm
    · exact le_max_left ..
    · exact (ih hm).trans (le_max_right ..)

theorem magnitude (q : ℚ) : |q| ≤ (height q : ℚ) := by
  have hd : (1:ℚ) ≤ q.den := by exact_mod_cast q.pos
  calc
    |q| = |(q.num:ℚ)| / q.den := by conv_lhs => rw [←q.num_div_den,abs_div,abs_of_nonneg (show 0≤(q.den:ℚ) by positivity)]
    _ ≤ |(q.num:ℚ)| := div_le_self (abs_nonneg _) hd
    _ = (q.num.natAbs:ℚ) := by rw [Nat.cast_natAbs,Int.cast_abs]
    _ ≤ _ := by exact_mod_cast (le_max_left q.num.natAbs q.den)

private theorem addCap {a b : ℚ} {A B : ℕ} (ha : a.den ≤ A) (hb : b.den ≤ B) :
    (a+b).den ≤ A*B :=
  (Nat.le_of_dvd (Nat.mul_pos a.pos b.pos) (Rat.add_den_dvd ..)).trans (Nat.mul_le_mul ha hb)

private theorem subCap {a b : ℚ} {A B : ℕ} (ha : a.den ≤ A) (hb : b.den ≤ B) :
    (a-b).den ≤ A*B :=
  (Nat.le_of_dvd (Nat.mul_pos a.pos b.pos) (Rat.sub_den_dvd ..)).trans (Nat.mul_le_mul ha hb)

private theorem mulCap {a b : ℚ} {A B : ℕ} (ha : a.den ≤ A) (hb : b.den ≤ B) :
    (a*b).den ≤ A*B :=
  (Nat.le_of_dvd (Nat.mul_pos a.pos b.pos) (Rat.mul_den_dvd ..)).trans (Nat.mul_le_mul ha hb)

private theorem distCap {c p : Point} {H : ℕ}
    (c₁ : c.1.den ≤ H) (c₂ : c.2.den ≤ H) (p₁ : p.1.den ≤ H) (p₂ : p.2.den ≤ H) :
    (distSq c p).den ≤ H^8 := by
  have s₁ := subCap p₁ c₁
  have s₂ := subCap p₂ c₂
  rw [distSq,pow_two,pow_two]
  exact (addCap (mulCap s₁ s₁) (mulCap s₂ s₂)).trans_eq (by ring)

theorem margin (g : Constraint) (p : Point) (H : ℕ) (hH : 0<H)
    (hp : ∀ z ∈ p.1::p.2::data g, height z ≤ H) (pos : 0 < value g p) :
    1/(H:ℚ)^9 ≤ value g p := by
  have den (z) (h : z ∈ p.1::p.2::data g) := (le_max_right z.num.natAbs z.den).trans (hp z h)
  have px := den p.1 (by simp)
  have py := den p.2 (by simp)
  have cap : (value g p).den ≤ H^9 := by
    cases g with
    | leftOf a b =>
      have x := subCap (den b.1 (by simp [data])) (den a.1 (by simp [data]))
      have y := subCap (den b.2 (by simp [data])) (den a.2 (by simp [data]))
      have u := subCap px (den a.1 (by simp [data]))
      have v := subCap py (den a.2 (by simp [data]))
      change (_ - _ : ℚ).den ≤ H^9
      calc
        _ ≤ _ := subCap (mulCap x v) (mulCap y u)
        _ = H^8 := by ring
        _ ≤ H^9 := Nat.pow_le_pow_right hH (by decide)
    | insideDisk c s =>
      have d := distCap (den c.1 (by simp [data])) (den c.2 (by simp [data])) px py
      exact (subCap (den s (by simp [data])) d).trans_eq (by ring)
    | outsideDisk c s =>
      have d := distCap (den c.1 (by simp [data])) (den c.2 (by simp [data])) px py
      exact (subCap d (den s (by simp [data]))).trans_eq (by ring)
  let q := value g p
  have pnum : (1:ℚ) ≤ q.num := by exact_mod_cast (show (1:ℤ) ≤ q.num from Rat.num_pos.mpr pos)
  have hden : 0 < (q.den:ℚ) := by exact_mod_cast q.pos
  change _ ≤ q
  calc
    _ ≤ 1/(q.den:ℚ) := one_div_le_one_div_of_le hden (by exact_mod_cast cap)
    _ ≤ (q.num:ℚ)/q.den := div_le_div_of_nonneg_right pnum hden.le
    _ = q := q.num_div_den

private theorem gapAbs {a b H : ℚ} (ha : |a|≤H) (hb : |b|≤H) : |a-b| ≤ 2*H := by
  calc
    _ ≤ |a|+|b| := abs_sub _ _
    _ ≤ _ := by linarith

private theorem square_error {p x c H δ : ℚ} (hp : |p|≤H) (hc : |c|≤H)
    (delta : 0<δ) (small : δ≤1) (close : |x-p|<δ) :
    |(x-c)^2-(p-c)^2| ≤ δ*(4*H+1) := by
  rw [show (x-c)^2-(p-c)^2=(x-p)*((x-p)+2*(p-c)) by ring,abs_mul]
  apply mul_le_mul close.le _ (abs_nonneg _) delta.le
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℚ)≤2)]
  linarith only [close.le,small,gapAbs hp hc]

theorem variation (g : Constraint) (p x : Point) (H δ : ℚ) (hH : 1≤H) (hd : 0<δ) (hd' : δ≤1)
    (hp : ∀ z ∈ p.1::p.2::data g, |z|≤H) (close : InsertionBox.inside p x δ) :
    |value g x-value g p| ≤ 10*H*δ := by
  have px := hp p.1 (by simp)
  have py := hp p.2 (by simp)
  cases g with
  | leftOf a b =>
    have diff : value (.leftOf a b) x - value (.leftOf a b) p =
      (b.1-a.1)*(x.2-p.2) - (b.2-a.2)*(x.1-p.1) := by unfold value orient; ring
    rw [diff]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul]
    have e₁ := mul_le_mul (gapAbs (hp b.1 (by simp [data])) (hp a.1 (by simp [data]))) close.2.le (abs_nonneg _) (by linarith : 0≤2*H)
    have e₂ := mul_le_mul (gapAbs (hp b.2 (by simp [data])) (hp a.2 (by simp [data]))) close.1.le (abs_nonneg _) (by linarith : 0≤2*H)
    nlinarith only [e₁,e₂,mul_nonneg hd.le (by linarith : 0≤H)]
  | insideDisk c s =>
    have e₁ := square_error px (hp c.1 (by simp [data])) hd hd' close.1
    have e₂ := square_error py (hp c.2 (by simp [data])) hd hd' close.2
    have eq : value (.insideDisk c s) x-value (.insideDisk c s) p =
        -(((x.1-c.1)^2-(p.1-c.1)^2)+((x.2-c.2)^2-(p.2-c.2)^2)) := by unfold value distSq; ring
    rw [eq,abs_neg]
    apply (abs_add_le ..).trans
    nlinarith only [e₁,e₂,mul_le_mul_of_nonneg_right hH hd.le]
  | outsideDisk c s =>
    have e₁ := square_error px (hp c.1 (by simp [data])) hd hd' close.1
    have e₂ := square_error py (hp c.2 (by simp [data])) hd hd' close.2
    have eq : value (.outsideDisk c s) x-value (.outsideDisk c s) p =
        ((x.1-c.1)^2-(p.1-c.1)^2)+((x.2-c.2)^2-(p.2-c.2)^2) := by unfold value distSq; ring
    rw [eq]
    apply (abs_add_le ..).trans
    nlinarith only [e₁,e₂,mul_le_mul_of_nonneg_right hH hd.le]

def radius (H : ℕ) : ℚ := 1/(16*(H:ℚ)^10)

def makeBox (p : Point) (gs : List Constraint) : CompletionBoxes.Box :=
  ⟨p,radius (maxHeight (inputs p gs))⟩

theorem preserves (p : Point) (gs : List Constraint)
    (strict : ∀ g ∈ gs, 0<value g p) :
    let b := makeBox p gs
    0 < b.radius ∧ ∀ x, b.contains x → ∀ g ∈ gs, 0<value g x := by
  let H := maxHeight (inputs p gs)
  have hH := maxHeight_pos (inputs p gs)
  have castH : (1:ℚ) ≤ H := by exact_mod_cast hH
  have castpos : 0 < (H:ℚ) := by linarith
  have denom : (1:ℚ) ≤ 16*(H:ℚ)^10 := by
    have : 1 ≤ (H:ℚ)^10 := one_le_pow₀ castH
    linarith
  have positive : 0 < radius H := by unfold radius; positivity
  have small : radius H ≤ 1 := (div_le_one (by positivity : 0<16*(H:ℚ)^10)).2 denom
  refine ⟨positive,?_⟩
  intro x close g hg
  have bounds : ∀ z ∈ p.1::p.2::data g, height z ≤ H := by
    intro z hz
    apply member_height
    simp only [inputs,List.mem_cons] at hz ⊢
    exact hz.imp_right (fun rest => rest.imp_right (fun hm => List.mem_flatMap.mpr ⟨g,hg,hm⟩))
  have m := margin g p H hH bounds (strict g hg)
  have v := variation g p x H (radius H) castH positive small
    (fun z hz => (magnitude z).trans (by exact_mod_cast bounds z hz)) close
  have key : 10*(H:ℚ)*radius H < 1/(H:ℚ)^9 := by unfold radius; field_simp; nlinarith only [pow_pos castpos 10]
  linarith only [(abs_le.mp v).1,key,m]

theorem denominator_budget (p : Point) (gs : List Constraint) (B : ℕ)
    (bound : ∀ z ∈ inputs p gs, height z ≤ 2^B) :
    16*(maxHeight (inputs p gs))^10 < 2^(10*B+5) := by
  have cap (qs : List ℚ) (h : ∀ z ∈ qs, height z ≤ 2^B) : maxHeight qs ≤ 2^B := by
    induction qs with
    | nil => exact Nat.one_le_pow _ _ (by decide)
    | cons a qs ih => exact max_le (h a (.head ..)) (ih fun z hz => h z (.tail _ hz))
  have power := Nat.pow_le_pow_left (cap _ bound) 10
  have idpow : (2^B : ℕ)^10 = 2^(10*B) := by rw [← pow_mul, Nat.mul_comm B 10]
  rw [idpow] at power
  rw [pow_add,show (2:ℕ)^5=32 by decide]
  have : 0 < (2:ℕ)^(10*B) := by positivity
  omega

end MostLikelyDelaunay.RationalClearance
