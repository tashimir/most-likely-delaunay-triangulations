-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.SamplingMoments

namespace MostLikelyDelaunay.DifferencesProduct
open SamplingMoments
open scoped BigOperators

variable {T : Type*} [Fintype T]

def Bounded (F : List T → ℝ) (n : ℕ) (c : ℝ) : Prop :=
  ∀ (l r : List T) (a b : T), l.length+r.length+1=n →
    |F (l++a::r)-F (l++b::r)|≤c

omit [Fintype T] in
private theorem prepend {F : List T → ℝ} {n : ℕ} {c : ℝ} (h : Bounded F (n+1) c)
    (i : T) : Bounded (fun xs=>F (i::xs)) n c := by
  intro l r a b len
  exact h (i::l) r a b (by simp only [List.length_cons];omega)

private theorem head_mean (p : T → ℝ) (hp : ∀ i,0≤p i) (total : ∑ i,p i=1)
    {n : ℕ} {F : List T → ℝ} {c : ℝ} (h : Bounded F (n+1) c) (i j : T) :
    |expect p n (fun xs=>F (i::xs))-expect p n (fun xs=>F (j::xs))|≤c := by
  have side (a b : T) : expect p n (fun xs=>F (a::xs))≤c+expect p n (fun xs=>F (b::xs)) := by
    calc
      _ ≤ expect p n (fun xs=>c+F (b::xs)) := by
        apply expect_mono p hp
        intro xs len
        have u:=(abs_le.mp (h [] xs a b (by simp [len]))).2
        simpa only [List.nil_append,sub_le_iff_le_add] using u
      _ = _ := (expect_add p n (fun _=>c) (fun xs=>F (b::xs))).trans (by rw [expect_const p total])
  rw [abs_le]
  constructor <;> linarith only [side i j,side j i]

theorem tensorize (p : T → ℝ) (hp : ∀ i,0≤p i) (total : ∑ i,p i=1)
    (t c k : ℝ) (one : ∀ g : T→ℝ, (∀ i j,|g i-g j|≤c) →
      (∑ i,p i*Real.exp (t*(g i-∑ j,p j*g j))) ≤ Real.exp k)
    (n : ℕ) (F : List T→ℝ) (h : Bounded F n c) :
    expect p n (fun xs=>Real.exp (t*(F xs-expect p n F)))≤Real.exp ((n:ℝ)*k) := by
  induction n generalizing F with
  | zero=>simp [expect]
  | succ n ih=>
    let g := fun a=>expect p n (fun xs=>F (a::xs))
    let m := ∑ a,p a*g a
    have centered (a : T) :
        expect p n (fun xs=>Real.exp (t*(F (a::xs)-m))) =
        Real.exp (t*(g a-m))*expect p n (fun xs=>Real.exp (t*(F (a::xs)-g a))) := by
      rw [←expect_scale]
      congr 1
      funext xs
      rw [←Real.exp_add]
      congr 1
      ring
    change (∑ a,p a*expect p n (fun xs=>Real.exp (t*(F (a::xs)-m))))≤_
    simp only [centered]
    calc
      _ ≤ ∑ a,p a*(Real.exp (t*(g a-m))*Real.exp ((n:ℝ)*k)) := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (ih (fun xs=>F (a::xs)) (prepend h a)) (Real.exp_nonneg _)) (hp a)
      _ = (∑ a,p a*Real.exp (t*(g a-m)))*Real.exp ((n:ℝ)*k) := by
        rw [Finset.sum_mul]
        simp only [mul_assoc]
      _ ≤ Real.exp k*Real.exp ((n:ℝ)*k) :=
        mul_le_mul_of_nonneg_right (one g (head_mean p hp total h)) (Real.exp_nonneg _)
      _ = Real.exp ((↑(n+1):ℝ)*k) := by rw [←Real.exp_add,Nat.cast_add,Nat.cast_one];congr 1;ring

theorem markov (p : T→ℝ) (hp : ∀ a,0≤p a) (n : ℕ) (F : List T→ℝ) (m u t : ℝ)
    (ht : 0≤t) : Real.exp (t*u)*expect p n (fun xs=>if m+u≤F xs then 1 else 0)≤
      expect p n (fun xs=>Real.exp (t*(F xs-m))) := by
  rw [←expect_scale]
  apply expect_mono p hp
  intro xs _
  split_ifs with h
  · rw [mul_one]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) ht
  · simpa only [mul_zero] using Real.exp_nonneg (t*(F xs-m))

theorem chernoff (p : T→ℝ) (hp : ∀ a,0≤p a) {n : ℕ} (hn : 0<n) (F : List T→ℝ)
    {c u : ℝ} (hc : 0<c) (hu : 0<u)
    (mgf : ∀ t : ℝ, expect p n (fun xs=>Real.exp (t*(F xs-expect p n F)))≤
      Real.exp ((n:ℝ)*(t^2*c^2/8))) :
    expect p n (fun xs=>if expect p n F+u≤F xs then 1 else 0)≤Real.exp (-(2*u^2)/((n:ℝ)*c^2)) := by
  have nh : (0:ℝ)<n := by exact_mod_cast hn
  let t := 4*u/((n:ℝ)*c^2)
  have ht : 0≤t := by dsimp [t];positivity
  have bound := (markov p hp n F (expect p n F) u t ht).trans (mgf t)
  have optimize : (n:ℝ)*(t^2*c^2/8)-t*u= -(2*u^2)/((n:ℝ)*c^2) := by
    dsimp [t]
    field_simp
    ring
  rw [←optimize,Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).2 ((mul_comm _ _).trans_le bound)

end MostLikelyDelaunay.DifferencesProduct
