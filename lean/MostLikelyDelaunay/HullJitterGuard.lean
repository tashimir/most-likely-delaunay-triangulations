-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullJitterOrder

set_option maxHeartbeats 800000

namespace MostLikelyDelaunay.HullJitterGuard
open IncirclePolynomial Set

def boxed (p : Point) (r : ℝ) := |p.1|≤r ∧ |p.2|≤r

private def wedge (p q : Point) := p.1*q.2-p.2*q.1

private theorem wedge_bound {p q : Point} {r s : ℝ} (hp : boxed p r) (hq : boxed q s) :
    |wedge p q| ≤ 2*r*s :=by
  have hr := (abs_nonneg _).trans hp.1
  calc _ ≤ |p.1*q.2|+|p.2*q.1| := abs_sub _ _
       _ ≤ r*s+r*s := by
         simp only [abs_mul];exact add_le_add (mul_le_mul hp.1 hq.2 (abs_nonneg _) hr)
            (mul_le_mul hp.2 hq.1 (abs_nonneg _) hr)
       _ = _ :=by ring

private theorem diff {p q : Point} {r : ℝ} (hp : boxed p r) (hq : boxed q r) :
    boxed (p-q) (2*r) :=by
  constructor
  · exact (abs_sub _ _).trans (by linarith [hp.1,hq.1])
  · exact (abs_sub _ _).trans (by linarith [hp.2,hq.2])

theorem orientation_error (a b c u v w : Point) {R K : ℝ} (ha : boxed a R) (hb : boxed b R)
    (hc : boxed c R) (hu : boxed u K) (hv : boxed v K) (hw : boxed w K) :
    |orient (a+u) (b+v) (c+w)-orient a b c| ≤ 16*R*K+8*K^2 := by
  have id : orient (a+u) (b+v) (c+w)-orient a b c=
      wedge (b-a) (w-u)+wedge (v-u) (c-a)+wedge (v-u) (w-u) :=by
    simp [orient,wedge];ring
  rw [id]
  calc _ ≤ |wedge (b-a) (w-u)+wedge (v-u) (c-a)|+|wedge (v-u) (w-u)| := abs_add_le _ _
       _ ≤ (|wedge (b-a) (w-u)|+|wedge (v-u) (c-a)|)+|wedge (v-u) (w-u)| := by gcongr;exact abs_add_le _ _
       _ ≤ (2*(2*R)*(2*K)+2*(2*K)*(2*R))+2*(2*K)*(2*K) :=add_le_add
            (add_le_add (wedge_bound (diff hb ha) (diff hw hu)) (wedge_bound (diff hv hu) (diff hc ha)))
            (wedge_bound (diff hv hu) (diff hw hu))
       _ = _ := by ring

private theorem injective_of_triangles {I : Type*} [Fintype I] (n : 4≤Fintype.card I) (p:I→Point)
    (gen : ∀ a b c,a≠b → a≠c → b≠c → orient (p a) (p b) (p c)≠0) : Function.Injective p :=by
  classical
  intro a b eq
  by_contra ne
  have less : ({a,b}:Finset I).card < (Finset.univ : Finset I).card :=by
    rw [Finset.card_univ];have := Finset.card_le_two (a:=a) (b:=b);omega
  obtain ⟨c,_,hc⟩:=Finset.exists_mem_notMem_of_card_lt_card less
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
  apply gen a b c ne (Ne.symm hc.1) (Ne.symm hc.2)
  simp [eq,orient]

theorem preserve_labels {I : Type*} [Fintype I] (p d : I→Point) (n : 4≤Fintype.card I)
    {R τ δ : ℝ} (_r : 0<R) (τ₀ : 0≤τ) (τ₁ : τ≤1) (dp : 0<δ) (step : 32*τ*R^2≤δ)
    (base : ∀ i,boxed (p i) R) (move : ∀ i,boxed (d i) (τ*R))
    (margin : ∀ a b c,a≠b → a≠c → b≠c → δ < |orient (p a) (p b) (p c)|) (i:I) :
    p i ∉ convexHull ℝ (range (fun j : {j:I // j≠i}=>p j)) ↔
    (p i+d i) ∉ convexHull ℝ (range (fun j : {j:I // j≠i}=>p j+d j)) :=by
  let q (i:I):=p i+d i
  have err (a b c:I) : |orient (q a) (q b) (q c)-orient (p a) (p b) (p c)| < δ :=by
    have cal:=orientation_error _ _ _ _ _ _ (base a) (base b) (base c) (move a) (move b) (move c)
    have hτ : τ^2≤τ := by nlinarith only [mul_nonneg τ₀ (sub_nonneg.mpr τ₁)]
    have upper : 16*R*(τ*R)+8*(τ*R)^2≤(3/4)*δ :=by
      nlinarith only [mul_le_mul_of_nonneg_right hτ (sq_nonneg R),step]
    exact cal.trans_lt (upper.trans_lt (by linarith))
  have compare (a b c:I) (ab:a≠b) (ac:a≠c) (bc:b≠c) :=margin a b c ab ac bc
  have gen (a b c:I) (ab:a≠b) (ac:a≠c) (bc:b≠c) : orient (p a) (p b) (p c)≠0 :=by
    intro e;simpa [e] using (dp.trans (compare a b c ab ac bc))
  have gq (a b c:I) (ab:a≠b) (ac:a≠c) (bc:b≠c) : orient (q a) (q b) (q c)≠0 :=by
    intro e
    have h:=err a b c
    rw [e,zero_sub,abs_neg] at h
    exact h.not_gt (compare a b c ab ac bc)
  have turn (a b c:I) : 0<orient (p a) (p b) (p c) ↔ 0<orient (q a) (q b) (q c) :=by
    by_cases ab:a=b
    · simp [ab,orient]
    by_cases ac:a=c
    · simp [ac,orient]
    by_cases bc:b=c
    · simp [bc,orient,mul_comm]
    have bounds:=abs_lt.mp (err a b c)
    rcases lt_abs.mp (compare a b c ab ac bc) with h|h <;> constructor <;> intro pos <;> linarith
  exact HullJitterOrder.same_labels p q n (injective_of_triangles n p gen)
    (injective_of_triangles n q gq) gen gq turn i

end MostLikelyDelaunay.HullJitterGuard
