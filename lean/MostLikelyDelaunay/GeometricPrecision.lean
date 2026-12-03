-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.IntegerCutoff

open MeasureTheory

namespace MostLikelyDelaunay.GeometricPrecision

noncomputable def first (C γ z : ℝ) : ℕ := max 1 ⌈(C/z)^γ⁻¹⌉₊

theorem first_le_iff {C γ z : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) (hz : 0 < z) (j : ℕ) :
    first C γ z ≤ j ↔ 1 ≤ j ∧ C/(j:ℝ)^γ ≤ z := by
  rw [first,max_le_iff,Nat.ceil_le]
  by_cases ok : 1 ≤ j
  · have hj : 0 < (j:ℝ) := by exact_mod_cast ok
    have hjp := Real.rpow_pos_of_pos hj γ
    simp only [ok,true_and]
    constructor
    · intro h
      have pow := Real.rpow_le_rpow (by positivity) h hγ.le
      rw [Real.rpow_inv_rpow (by positivity) hγ.ne'] at pow
      exact (div_le_iff₀ hjp).2 (by nlinarith only [(div_le_iff₀ hz).1 pow])
    · intro h
      apply (Real.rpow_le_rpow_iff (by positivity) hj.le hγ).1
      rw [Real.rpow_inv_rpow (by positivity) hγ.ne']
      exact (div_le_iff₀ hz).2 (by nlinarith only [(div_le_iff₀ hjp).1 h])
  · simp [ok]

def firstInteger (A p q u v : ℕ) : ℕ :=
  if (A*v)^q ≤ u^q*1^p then 1
  else if (A*v)^q ≤ u^q*2^p then 2
  else IntegerCutoff.compute A p q u v

theorem firstInteger_correct (A p q u v : ℕ) (hp : 0<p) (hq : 0<q) (hu : 0<u) (hv : 0<v) :
    firstInteger A p q u v = first A ((p:ℝ)/q) ((u:ℝ)/v) := by
  let k := first A ((p:ℝ)/q) ((u:ℝ)/v)
  have hγ : 0 < (p:ℝ)/q := by positivity
  have hz : 0 < (u:ℝ)/v := by positivity
  have spec (j : ℕ) (hj : 1 ≤ j) : (A*v)^q ≤ u^q*j^p ↔ k ≤ j := by
    rw [show k ≤ j ↔ _ from first_le_iff (Nat.cast_nonneg A) hγ hz j,and_iff_right hj]
    exact (TailScales.integer_test A j p q u v hj hq hv).symm
  have one : 1 ≤ k := le_max_left ..
  unfold firstInteger
  split
  · rename_i yes; exact le_antisymm one ((spec 1 (by decide)).1 yes)
  · rename_i no1
    have h1 := mt (spec 1 (by decide)).2 no1
    split
    · rename_i yes
      exact le_antisymm (by omega : 2 ≤ k) ((spec 2 (by decide)).1 yes)
    · rename_i no2
      have h2 := mt (spec 2 (by decide)).2 no2
      rw [IntegerCutoff.compute_eq_cutoff A p q u v hp hq hu hv]
      change max 3 _ = max 1 _
      dsimp [k,first] at h2
      omega

def radiusIndex (A B p q u v n : ℕ) : ℕ := firstInteger A p q (B*u) (v*256*n)

theorem radiusIndex_correct (A B p q u v n : ℕ)
    (hB : 0<B) (hp : 0<p) (hq : 0<q) (hu : 0<u) (hv : 0<v) (hn : 0<n) :
    radiusIndex A B p q u v n = first ((A:ℝ)/B) ((p:ℝ)/q) (((u:ℝ)/v)/(256*n)) := by
  rw [radiusIndex,firstInteger_correct A p q (B*u) (v*256*n) hp hq (by positivity) (by positivity)]
  have hh : (A:ℝ)/((B*u:ℕ)/(v*256*n:ℕ):ℝ) = ((A:ℝ)/B)/(((u:ℝ)/v)/(256*n)) := by
    push_cast
    field_simp
  unfold first; rw [hh]

theorem confinement {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (size : Ω → ℝ)
    {C γ β : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) (hβ : 0 < β) (n : ℕ) (hn : 0<n)
    (tail : ∀ s : ℕ, 1 ≤ s → μ.real {x | (2:ℝ)^s < size x} ≤ C/(s:ℝ)^γ) :
    let s := first C γ (β/(256*n))
    1 ≤ s ∧ 256*(n:ℝ)*μ.real {x | (2:ℝ)^s < size x} ≤ β ∧
      (s:ℝ) ≤ 1 + (256*C*n/β)^γ⁻¹ := by
  let z := β/(256*n)
  have hz : 0 < z := by dsimp [z]; positivity
  let s := first C γ z
  have ok := (first_le_iff hC hγ hz s).1 (le_refl s)
  have rare := (le_div_iff₀ (by positivity : 0 < 256*(n:ℝ))).1 ((tail s ok.1).trans ok.2)
  refine ⟨ok.1,by linarith only [rare],?_⟩
  have eq : C/z = 256*C*n/β := by dsimp [z]; field_simp
  change (first C γ z : ℝ) ≤ _
  rw [first,Nat.cast_max,Nat.cast_one,eq]
  have p0 : 0 ≤ (256*C*n/β)^γ⁻¹ := by positivity
  apply max_le (by linarith)
  linarith only [Nat.ceil_lt_add_one p0]

noncomputable def tolerance (β L : ℝ) (M : ℕ) : ℝ := β/(16*L*M*(2:ℝ)^M)

theorem tolerance_budget {β L P : ℝ} (M : ℕ) (hM : 0<M) (hL : 0<L) (hβ : 0 ≤ β)
    (hP : 1/(2:ℝ)^M ≤ P) :
    2*L*M*tolerance β L M = β/(8*(2:ℝ)^M) ∧ 2*L*M*tolerance β L M ≤ β*P/8 := by
  have eq : 2*L*M*tolerance β L M = β/(8*(2:ℝ)^M) := by
    unfold tolerance; field_simp; ring
  refine ⟨eq,?_⟩
  rw [eq,show β/(8*(2:ℝ)^M) = β*(1/(2:ℝ)^M)/8 by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP hβ) (by norm_num)

theorem tolerance_ratio (u v a b M : ℕ) (hv : 0<v) (ha : 0<a) (hb : 0<b) (hM : 0<M) :
    tolerance ((u:ℝ)/v) ((a:ℝ)/b) M = ((u*b : ℕ):ℝ)/((16*v*a*M*2^M : ℕ):ℝ) := by
  unfold tolerance
  push_cast
  field_simp

end MostLikelyDelaunay.GeometricPrecision
