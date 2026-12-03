-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.IncirclePolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace MostLikelyDelaunay.LocalCircumdisk

open IncirclePolynomial

noncomputable def radius (p : Point) : ℝ := Real.sqrt (normSq p)

noncomputable def sqdist (p z : Point) : ℝ := normSq (p-z)

private def cross (p z : Point) : ℝ := p.1*z.2-p.2*z.1

theorem radius_nonneg (p : Point) : 0 ≤ radius p := Real.sqrt_nonneg _

theorem sq_radius (p : Point) : radius p ^ 2 = normSq p :=
  Real.sq_sqrt (by unfold normSq; positivity)

private theorem cross_bound (p q : Point) : |cross p q| ≤ radius p * radius q := by
  have id : cross p q ^ 2 + dot p q ^ 2 = normSq p * normSq q := by
    unfold cross dot normSq; ring
  have id' : (radius p * radius q)^2 = normSq p * normSq q := by
    rw [mul_pow,sq_radius,sq_radius]
  exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith only [id,id',sq_nonneg (dot p q)])
    (mul_nonneg (radius_nonneg p) (radius_nonneg q))

private theorem dot_bound (p q : Point) : |dot p q| ≤ radius p * radius q := by
  have h : dot p q ^ 2 + cross p q ^ 2 = normSq p * normSq q := by unfold cross dot normSq; ring
  apply le_of_sq_le_sq _ (mul_nonneg (radius_nonneg p) (radius_nonneg q))
  rw [sq_abs,mul_pow,sq_radius,sq_radius]
  nlinarith only [h,sq_nonneg (cross p q)]

private theorem orient_split (p q x : Point) :
    orient p q x = cross p q + cross q x + cross x p := by unfold orient cross; ring

theorem orient_bound (p q x : Point) :
    |orient p q x| ≤ radius p * radius q + radius q * radius x + radius x * radius p := by
  rw [orient_split]
  calc
    _ ≤ |cross p q+cross q x| + |cross x p| := abs_add_le _ _
    _ ≤ |cross p q|+|cross q x|+|cross x p| := by linarith only [abs_add_le (cross p q) (cross q x)]
    _ ≤ _ := add_le_add (add_le_add (cross_bound _ _) (cross_bound _ _)) (cross_bound _ _)

noncomputable def radialError (a b c x : Point) : ℝ :=
  (normSq a-1)*orient b c x - (normSq b-1)*orient a c x + (normSq c-1)*orient a b x

theorem radial_split (a b c x : Point) :
    incircle a b c x = radialError a b c x - (normSq x-1)*orient a b c :=
  shifted a b c x 1

private theorem sq_deviation (p : Point) {u : ℝ} (hu : u ≤ 1/800)
    (hp : |radius p-1| ≤ u) : |normSq p-1| ≤ (21/10)*u := by
  have hi : radius p+1 ≤ 21/10 := by linarith only [(abs_le.mp hp).2,hu]
  have eq : normSq p-1 = (radius p-1)*(radius p+1) := by rw [←sq_radius]; ring
  rw [eq,abs_mul,abs_of_nonneg (by linarith only [radius_nonneg p] : 0 ≤ radius p+1),mul_comm]
  exact mul_le_mul hi hp (abs_nonneg _) (by norm_num)

private theorem orient_near (p q x : Point) {u : ℝ} (hu : u ≤ 1/800)
    (hp : |radius p-1| ≤ u) (hq : |radius q-1| ≤ u) :
    |orient p q x| ≤ 3*(radius x+1) := by
  have p' : radius p ≤ 11/10 := by linarith only [(abs_le.mp hp).2,hu]
  have q' : radius q ≤ 11/10 := by linarith only [(abs_le.mp hq).2,hu]
  have pq := mul_le_mul p' q' (radius_nonneg q) (by norm_num)
  have qx := mul_le_mul_of_nonneg_right q' (radius_nonneg x)
  have xp := mul_le_mul_of_nonneg_left p' (radius_nonneg x)
  linarith only [orient_bound p q x,pq,qx,xp,radius_nonneg x]

theorem radial_error_bound (a b c x : Point) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 1/800)
    (ha : |radius a-1| ≤ u) (hb : |radius b-1| ≤ u) (hc : |radius c-1| ≤ u) :
    |radialError a b c x| ≤ 20*u*(radius x+1) := by
  have term (p q s : Point) (hp : |radius p-1|≤u) (hq : |radius q-1|≤u) (hs : |radius s-1|≤u) :
      |(normSq p-1)*orient q s x| ≤ (21/10*u)*(3*(radius x+1)) := by
    rw [abs_mul]
    exact mul_le_mul (sq_deviation p hu hp) (orient_near q s x hu hq hs) (abs_nonneg _) (by positivity)
  unfold radialError
  apply (abs_add_le _ _).trans
  have t := abs_sub ((normSq a-1)*orient b c x) ((normSq b-1)*orient a c x)
  linarith only [t, term a b c ha hb hc,term b a c hb ha hc,term c a b hc ha hb,
    mul_nonneg h0 (radius_nonneg x), h0]

theorem circle_power (a b c x o : Point) {R₂ : ℝ}
    (ha : sqdist a o = R₂) (hb : sqdist b o = R₂) (hc : sqdist c o = R₂) :
    incircle a b c x = orient a b c * (R₂ - sqdist x o) := by
  have eq : incircle a b c x = (sqdist a o-R₂)*orient b c x -
      (sqdist b o-R₂)*orient a c x + (sqdist c o-R₂)*orient a b x -
      (sqdist x o-R₂)*orient a b c := by
    simp only [sqdist,normSq,incircle,orient,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [eq,ha,hb,hc]
  ring

theorem disk_bound (a b c x o : Point) {u r R₂ : ℝ}
    (h0 : 0 ≤ u) (hu : u ≤ 1/800) (hr : 0 < r) (hur : u ≤ r/800)
    (ha : |radius a-1| ≤ u) (hb : |radius b-1| ≤ u) (hc : |radius c-1| ≤ u)
    (harea : r/2 ≤ |orient a b c|)
    (ha' : sqdist a o = R₂) (hb' : sqdist b o = R₂) (hc' : sqdist c o = R₂)
    (hx : sqdist x o ≤ R₂) : radius x < 11/10 := by
  by_contra! h
  have hpow := circle_power a b c x o ha' hb' hc'
  have heq : orient a b c * (normSq x-1 + (R₂-sqdist x o)) = radialError a b c x := by
    linarith only [hpow, radial_split a b c x]
  have far : (radius x+1)/10 ≤ normSq x-1 := by
    rw [←sq_radius]
    nlinarith only [mul_nonneg (show 0 ≤ radius x-11/10 by linarith) (show 0 ≤ radius x+1 by linarith)]
  have add : (radius x+1)/10 ≤ normSq x-1 + (R₂-sqdist x o) := by linarith only [far,hx]
  have pos : 0 ≤ (radius x+1)/10 := by linarith only [radius_nonneg x]
  have cmp := mul_le_mul harea add pos (abs_nonneg _)
  rw [←abs_of_nonneg (pos.trans add), ←abs_mul,heq] at cmp
  have err := radial_error_bound a b c x h0 hu ha hb hc
  have ue := mul_le_mul_of_nonneg_right hur (show 0 ≤ radius x+1 by linarith only [radius_nonneg x])
  nlinarith only [cmp,err,ue,mul_pos hr (show 0 < radius x+1 by linarith only [radius_nonneg x])]

private theorem radius_neg (p : Point) : radius (-p) = radius p := by simp [radius,normSq]

private theorem radius_triangle (p q : Point) : radius (p+q) ≤ radius p+radius q := by
  apply le_of_sq_le_sq _ (add_nonneg (radius_nonneg p) (radius_nonneg q))
  have eq : normSq (p+q) = normSq p + normSq q + 2*dot p q := by
    simp only [normSq,dot,Prod.fst_add,Prod.snd_add]; ring
  rw [sq_radius,eq,← sq_radius p,← sq_radius q]
  linarith only [(abs_le.mp (dot_bound p q)).2]

private theorem radius_sub_le (p q : Point) : radius (p-q) ≤ radius p + radius q := by
  simpa only [sub_eq_add_neg,radius_neg] using radius_triangle p (-q)

theorem radial_displacement (p e : Point) {u : ℝ} (hp : radius p = 1) (he : radius e ≤ u) :
    |radius (p+e)-1| ≤ u := by
  have upper := radius_triangle p e
  have lower := radius_triangle (p+e) (-e)
  rw [add_neg_cancel_right,radius_neg] at lower
  exact abs_le.mpr ⟨by linarith only [lower,hp,he],by linarith only [upper,hp,he]⟩

private theorem orient_increment (p q s e f h : Point) :
    orient (p+e) (q+f) (s+h)-orient p q s =
      cross e (q-s) + cross f (s-p) + cross h (p-q) + orient e f h := by
  simp only [orient,cross,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; ring

theorem orientation_change (p q s e f h : Point) {u : ℝ}
    (hp : radius p = 1) (hq : radius q = 1) (hs : radius s = 1)
    (he : radius e ≤ u) (hf : radius f ≤ u) (hh : radius h ≤ u) :
    |orient (p+e) (q+f) (s+h)-orient p q s| ≤ 6*u+3*u^2 := by
  have h0 := (radius_nonneg e).trans he
  have lin (a b z : Point) (ha : radius a=1) (hb : radius b=1) (hz : radius z ≤ u) :
      |cross z (a-b)| ≤ u*2 := by
    apply (cross_bound _ _).trans
    exact mul_le_mul hz (by linarith only [ha,hb,radius_sub_le a b]) (radius_nonneg _) h0
  have quad (a b : Point) (ha : radius a≤u) (hb : radius b≤u) : radius a * radius b ≤ u^2 := by
    simpa only [pow_two] using mul_le_mul ha hb (radius_nonneg _) h0
  have ot : |orient e f h| ≤ 3*u^2 := by
    linarith only [orient_bound e f h,quad e f he hf,quad f h hf hh,quad h e hh he]
  rw [orient_increment]
  calc
    _ ≤ |cross e (q-s) + cross f (s-p) + cross h (p-q)| + |orient e f h| := abs_add_le _ _
    _ ≤ _ := by
      have h₁ := lin q s e hq hs he
      have h₂ := lin s p f hs hp hf
      have h₃ := lin p q h hp hq hh
      have s₁ := abs_add_le (cross e (q-s)) (cross f (s-p))
      have s₂ := abs_add_le (cross e (q-s)+cross f (s-p)) (cross h (p-q))
      linarith only [h₁,h₂,h₃,s₁,s₂,ot]

theorem orientation_stability (p q s e f h : Point) {u r : ℝ}
    (hu : u ≤ 1/800) (hr : 0 < r) (hur : u ≤ r/800)
    (hp : radius p = 1) (hq : radius q = 1) (hs : radius s = 1)
    (ha : r ≤ |orient p q s|) (he : radius e ≤ u) (hf : radius f ≤ u) (hh : radius h ≤ u)
    : r/2 ≤ |orient (p+e) (q+f) (s+h)| ∧
      (0 < orient (p+e) (q+f) (s+h) ↔ 0 < orient p q s) := by
  let B := orient p q s
  let N := orient (p+e) (q+f) (s+h)
  have h0 := (radius_nonneg e).trans he
  have changeBound : |N-B| ≤ 6*u+3*u^2 := orientation_change p q s e f h hp hq hs he hf hh
  have tri : |B| ≤ |N|+|N-B| := by
    have t := abs_add_le N (-(N-B))
    simpa only [abs_neg,show N + -(N-B) = B by ring] using t
  change r ≤ |B| at ha
  have small : |N-B| ≤ r/2 := by
    nlinarith only [changeBound,hur,mul_le_mul_of_nonneg_right hu h0]
  refine ⟨by linarith only [tri,ha,small],?_⟩
  change (0 < N ↔ 0 < B)
  rcases le_or_gt B 0 with hB | hB
  · rw [abs_of_nonpos hB] at ha
    have hN : N ≤ 0 := by linarith only [(abs_le.mp small).2,ha,hr]
    simp [not_lt.mpr hB,not_lt.mpr hN]
  · rw [abs_of_pos hB] at ha
    have hN : 0 < N := by linarith only [(abs_le.mp small).1,ha,hr]
    simp [hB,hN]

theorem perturbed_disk (p q s e f h x o : Point) {u r R₂ : ℝ}
    (hu : u ≤ 1/800) (hr : 0 < r) (hur : u ≤ r/800)
    (hp : radius p = 1) (hq : radius q = 1) (hs : radius s = 1)
    (ha : r ≤ |orient p q s|) (he : radius e ≤ u) (hf : radius f ≤ u) (hh : radius h ≤ u)
    (hp' : sqdist (p+e) o = R₂) (hq' : sqdist (q+f) o = R₂) (hs' : sqdist (s+h) o = R₂)
    (hx : sqdist x o ≤ R₂) : normSq x < (11/10:ℝ)^2 := by
  have h0 := (radius_nonneg e).trans he
  have hN := (orientation_stability p q s e f h hu hr hur hp hq hs ha he hf hh).1
  have bound := disk_bound (p+e) (q+f) (s+h) x o h0 hu hr hur
    (radial_displacement p e hp he) (radial_displacement q f hq hf)
    (radial_displacement s h hs hh) hN hp' hq' hs' hx
  rw [←sq_radius]
  exact sq_lt_sq' (by linarith only [radius_nonneg x]) bound

noncomputable def center (p q s : Point) : Point :=
  (((normSq q-normSq p)*(s.2-p.2) - (q.2-p.2)*(normSq s-normSq p))/(2*orient p q s),
   ((q.1-p.1)*(normSq s-normSq p) - (normSq q-normSq p)*(s.1-p.1))/(2*orient p q s))

private theorem distance_difference (q p z : Point) :
    sqdist q z - sqdist p z = normSq q-normSq p-2*dot (q-p) z := by
  simp [sqdist,normSq,dot]; ring

theorem center_equidistant (p q s : Point) (ho : orient p q s ≠ 0) :
    sqdist q (center p q s) = sqdist p (center p q s) ∧
    sqdist s (center p q s) = sqdist p (center p q s) := by
  have n : 2*orient p q s ≠ 0 := mul_ne_zero (by norm_num) ho
  constructor <;> apply sub_eq_zero.mp <;> rw [distance_difference] <;>
    simp only [center,dot,Prod.fst_sub,Prod.snd_sub] <;>
    field_simp [n] <;> unfold orient <;> ring

noncomputable def circumdisk (p q s : Point) : Set Point :=
  {x | sqdist x (center p q s) ≤ sqdist p (center p q s)}

theorem circumdisk_contained (p q s e f h : Point) {u r : ℝ}
    (hu : u ≤ 1/800) (hr : 0 < r) (hur : u ≤ r/800)
    (hp : radius p = 1) (hq : radius q = 1) (hs : radius s = 1)
    (ha : r ≤ |orient p q s|) (he : radius e ≤ u) (hf : radius f ≤ u) (hh : radius h ≤ u) :
    circumdisk (p+e) (q+f) (s+h) ⊆ {x | normSq x < (11/10:ℝ)^2} := by
  have oa := (orientation_stability p q s e f h hu hr hur hp hq hs ha he hf hh).1
  have ho := abs_pos.mp ((half_pos hr).trans_le oa)
  have eq := center_equidistant (p+e) (q+f) (s+h) ho
  intro x hx
  exact perturbed_disk p q s e f h x _ hu hr hur hp hq hs ha he hf hh rfl eq.1 eq.2 hx

theorem reinsert_witness {I : Type*} (sites : I → Point) (large allowed : Set I)
    (o : Point) (R₂ : ℝ)
    (retained : ∀ i ∈ allowed, i ∉ large → R₂ ≤ sqdist (sites i) o)
    (reinserted : ∃ i ∈ allowed, sqdist (sites i) o < R₂)
    (confined : ∀ x, sqdist x o ≤ R₂ → normSq x < (11/10:ℝ)^2) :
    ∃ i ∈ large, i ∈ allowed ∧ sqdist (sites i) o < R₂ ∧ normSq (sites i) < (11/10:ℝ)^2 := by
  obtain ⟨i,hi,inside⟩ := reinserted
  exact ⟨i, not_not.mp (fun h => inside.not_ge (retained i hi h)),hi,inside,confined _ inside.le⟩

end MostLikelyDelaunay.LocalCircumdisk
