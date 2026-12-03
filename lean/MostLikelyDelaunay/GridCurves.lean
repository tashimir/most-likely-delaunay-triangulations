-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.IncirclePolynomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MostLikelyDelaunay.GridCurves

abbrev Point := ℚ × ℚ

theorem line_card (X Y : Finset ℚ) {k : ℕ} (hx : X.card = k) (hy : Y.card = k)
    (a b c : ℚ) (nonzero : a ≠ 0 ∨ b ≠ 0) :
    ((X ×ˢ Y).filter (fun p => a*p.1 + b*p.2 = c)).card ≤ k := by
  let S := (X ×ˢ Y).filter (fun p => a*p.1 + b*p.2 = c)
  change S.card ≤ k
  by_cases hb : b = 0
  · have ha : a ≠ 0 := nonzero.resolve_right (not_not_intro hb)
    have inj : Set.InjOn Prod.snd (S : Set Point) := by
      intro p hp q hq eq
      have e₁ := (Finset.mem_filter.mp hp).2
      have e₂ := (Finset.mem_filter.mp hq).2
      rw [hb,zero_mul,add_zero] at e₁ e₂
      exact Prod.ext (mul_left_cancel₀ ha (e₁.trans e₂.symm)) eq
    rw [← Finset.card_image_of_injOn inj,← hy]
    apply Finset.card_le_card
    intro y h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  · have inj : Set.InjOn Prod.fst (S : Set Point) := by
      intro p hp q hq eq
      have e₁ := (Finset.mem_filter.mp hp).2
      have e₂ := (Finset.mem_filter.mp hq).2
      change p.1=q.1 at eq
      rw [eq] at e₁
      exact Prod.ext eq (mul_left_cancel₀ hb (add_left_cancel (e₁.trans e₂.symm)))
    rw [← Finset.card_image_of_injOn inj,← hx]
    apply Finset.card_le_card
    intro x h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1

theorem circle_card (X Y : Finset ℚ) {k : ℕ} (hx : X.card = k) (u v r : ℚ) :
    ((X ×ˢ Y).filter (fun p => (p.1-u)^2+(p.2-v)^2=r)).card ≤ 2*k := by
  let S := (X ×ˢ Y).filter (fun p => (p.1-u)^2+(p.2-v)^2=r)
  let encode (p : Point) := (p.1, decide (v ≤ p.2))
  have inj : Set.InjOn encode (S : Set Point) := by
    intro p hp q hq h
    have x : p.1 = q.1 := congrArg (fun z : ℚ × Bool => z.1) h
    have same : (v ≤ p.2) ↔ (v ≤ q.2) := by simpa [encode] using congrArg Prod.snd h
    have e₁ := (Finset.mem_filter.mp hp).2
    have e₂ := (Finset.mem_filter.mp hq).2
    rw [x] at e₁
    have roots : (p.2-q.2)*(p.2+q.2-2*v)=0 := by nlinarith only [e₁,e₂]
    apply Prod.ext x
    rcases mul_eq_zero.mp roots with diff | sum
    · exact sub_eq_zero.mp diff
    · by_cases hp' : v ≤ p.2
      · linarith only [hp',same.mp hp',sum]
      · have hq' := mt same.mpr hp'
        linarith only [lt_of_not_ge hp',lt_of_not_ge hq',sum]
  change S.card ≤ 2*k
  rw [← Finset.card_image_of_injOn inj]
  calc
    _ ≤ (X ×ˢ (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1,Finset.mem_univ _⟩
    _ = 2*k := by simp [Finset.card_product,hx,Nat.mul_comm]

def orient (a b c : Point) : ℚ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def normSq (p : Point) : ℚ := p.1^2 + p.2^2

def incircle (a b c x : Point) : ℚ :=
  normSq a * orient b c x - normSq b * orient a c x +
  normSq c * orient a b x - normSq x * orient a b c

def realPoint (p : Point) : IncirclePolynomial.Point := (p.1,p.2)

theorem orient_real (a b c : Point) :
    IncirclePolynomial.orient (realPoint a) (realPoint b) (realPoint c) = (orient a b c : ℝ) := by
  simp [IncirclePolynomial.orient,realPoint,orient]

theorem incircle_real (a b c x : Point) :
    IncirclePolynomial.incircle (realPoint a) (realPoint b) (realPoint c) (realPoint x) =
    (incircle a b c x : ℝ) := by
  unfold IncirclePolynomial.incircle IncirclePolynomial.orient IncirclePolynomial.normSq realPoint incircle orient normSq
  simp only [pow_two]
  push_cast
  rfl

theorem pair_card (X Y : Finset ℚ) {k : ℕ} (hx : X.card = k) (hy : Y.card = k)
    (a b : Point) (hne : a ≠ b) :
    ((X ×ˢ Y).filter (fun p => orient a b p = 0)).card ≤ k := by
  have nz : a.2-b.2 ≠ 0 ∨ b.1-a.1 ≠ 0 := by
    by_contra! h
    exact hne (Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1))
  apply Finset.card_le_card _ |>.trans (line_card X Y hx hy (a.2-b.2) (b.1-a.1)
    ((a.2-b.2)*a.1+(b.1-a.1)*a.2) nz)
  intro p hp
  obtain ⟨mem,zero⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨mem,by unfold orient at zero; linarith only [zero]⟩

theorem circle_equation (a b c : Point) (hn : orient a b c ≠ 0) :
    ∃ u v r : ℚ, ∀ p, incircle a b c p = 0 ↔ (p.1-u)^2+(p.2-v)^2=r := by
  let D := orient a b c
  let A := normSq a*(b.2-c.2)-normSq b*(a.2-c.2)+normSq c*(a.2-b.2)
  let B := normSq a*(c.1-b.1)-normSq b*(c.1-a.1)+normSq c*(b.1-a.1)
  let C := incircle a b c (0,0)
  have nonzero : D ≠ 0 := hn
  let u := A/(2*D)
  let v := B/(2*D)
  let r := C/D + u^2 + v^2
  refine ⟨u,v,r,fun p => ?_⟩
  have canonical : incircle a b c p = C + A*p.1 + B*p.2 - D*(p.1^2+p.2^2) := by
    dsimp [A,B,C,D,incircle,orient,normSq]
    ring
  have coord : D * ((p.1-u)^2+(p.2-v)^2-r) = -incircle a b c p := by
    rw [canonical]
    dsimp only [r,u,v]
    field_simp [nonzero]
    ring
  constructor
  · intro h
    have eq : D * ((p.1-u)^2+(p.2-v)^2-r) = 0 := by rw [coord,h,neg_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nonzero)
  · intro h
    rw [h,sub_self,mul_zero] at coord
    exact neg_eq_zero.mp coord.symm

theorem triple_card (X Y : Finset ℚ) {k : ℕ} (hx : X.card = k)
    (a b c : Point) (hn : orient a b c ≠ 0) :
    ((X ×ˢ Y).filter (fun p => incircle a b c p = 0)).card ≤ 2*k := by
  obtain ⟨u,v,r,eq⟩ := circle_equation a b c hn
  apply Finset.card_le_card _ |>.trans (circle_card X Y hx u v r)
  intro p hp
  obtain ⟨mem,zero⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨mem,(eq p).1 zero⟩

end MostLikelyDelaunay.GridCurves
