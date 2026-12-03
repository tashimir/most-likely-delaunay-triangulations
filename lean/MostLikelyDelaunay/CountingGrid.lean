-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.CountingLocal
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Round

namespace MostLikelyDelaunay.CountingGrid
open CountingLocal IncirclePolynomial

def side (n : ℕ) := n.sqrt+1
def col (k : ℕ) {n} (i : Fin n) := i.val % k
def row (k : ℕ) {n} (i : Fin n) := i.val / k
def key (k : ℕ) {n} (i : Fin n) := (col k i,row k i)
def rims (k : ℕ) := Finset.range 6 ∪ (Finset.range 6).image (fun i=>k-1-i)
def boundary (n : ℕ) := Finset.univ.filter fun i : Fin n =>
  col (side n) i ∈ rims (side n) ∨ row (side n) i ∈ rims (side n)
def near (n : ℕ) (i : Fin n) := Finset.univ.filter fun j : Fin n =>
  |(col (side n) j:ℤ)-col (side n) i|≤5 ∧ |(row (side n) j:ℤ)-row (side n) i|≤5
def boxes {n} (p : Fin n→Point) : Prop :=
  ∀ i, |(p i).1-col (side n) i|≤1/16 ∧ |(p i).2-row (side n) i|≤1/16

private theorem side_pos (n : ℕ) : 0<side n := Nat.succ_pos _
private theorem count (n) : n<(side n)^2 := Nat.lt_succ_sqrt' n
theorem side_sq {n : ℕ} (hn : 1≤n) : (side n)^2 ≤ 4*n := by
  have pos : 1≤n.sqrt := (Nat.le_sqrt).mpr (by simpa using hn)
  have h := Nat.pow_le_pow_left (by omega : n.sqrt+1≤2*n.sqrt) 2
  dsimp [side]
  nlinarith only [Nat.sqrt_le n,h]

private theorem key_inj {n} (k : ℕ) : Function.Injective (@key k n) := by
  intro i j h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  change i.val%k=j.val%k at x
  change i.val/k=j.val/k at y
  apply Fin.ext
  calc i.val = i.val%k+k*(i.val/k) := (Nat.mod_add_div ..).symm
       _ = j.val := by rw [x,y,Nat.mod_add_div]

theorem limits {n} (i : Fin n) : col (side n) i < side n ∧ row (side n) i < side n := by
  refine ⟨Nat.mod_lt _ (side_pos n),(Nat.div_lt_iff_lt_mul (side_pos n)).mpr ?_⟩
  simpa only [sq] using i.isLt.trans (count n)

private theorem image_rim {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K R : Finset β) (S : Finset α) (f : α→β×β)
    (inside : ∀ i∈S, (f i).1∈K ∧ (f i).2∈K)
    (onRim : ∀ i∈S, (f i).1∈R ∨ (f i).2∈R) (injective : Function.Injective f) :
    S.card≤R.card*K.card+K.card*R.card := by
  have sub : S.image f ⊆ (R ×ˢ K) ∪ (K ×ˢ R) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    rcases onRim i hi with hr|hr
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hr,(inside i hi).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨(inside i hi).1,hr⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rwa [Finset.card_image_of_injective _ injective,Finset.card_product,Finset.card_product] at bound

theorem boundary_size (n : ℕ) : (boundary n).card≤24*side n := by
  let k := side n
  have sz : (rims k).card≤12 := by
    apply (Finset.card_union_le _ _).trans
    calc _ ≤ (Finset.range 6).card+(Finset.range 6).card := Nat.add_le_add_left Finset.card_image_le _
         _ = _ := by decide +kernel
  have inside (i : Fin n) (_ : i∈boundary n) :
      (key k i).1∈Finset.range k ∧ (key k i).2∈Finset.range k :=
    ⟨Finset.mem_range.mpr (limits i).1,Finset.mem_range.mpr (limits i).2⟩
  have rim (i : Fin n) (h : i∈boundary n) : (key k i).1∈rims k ∨ (key k i).2∈rims k :=
    (Finset.mem_filter.mp h).2
  have bound := image_rim (Finset.range k) (rims k) (boundary n) (key k) inside rim (key_inj k)
  rw [Finset.card_range] at bound
  change (boundary n).card≤24*k
  exact bound.trans (by nlinarith only [Nat.mul_le_mul_right k sz])

theorem near_size {n} (i : Fin n) : (near n i).card ≤ 121 := by
  let k := side n
  let f (j : Fin n) := ((col k j:ℤ),(row k j:ℤ))
  have inj : Function.Injective f := by
    intro a b e
    apply key_inj k
    apply Prod.ext
    · change col k a = col k b
      exact_mod_cast (show (col k a:ℤ)=(col k b:ℤ) from congrArg Prod.fst e)
    · change row k a = row k b
      exact_mod_cast (show (row k a:ℤ)=(row k b:ℤ) from congrArg Prod.snd e)
  have sub : (near n i).image f ⊆
      Finset.Icc ((col k i:ℤ)-5) ((col k i:ℤ)+5) ×ˢ Finset.Icc ((row k i:ℤ)-5) ((row k i:ℤ)+5) := by
    intro z hz
    obtain ⟨j,inside,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp inside).2
    have x := abs_le.mp a
    have y := abs_le.mp b
    apply Finset.mem_product.mpr
    change (col k j:ℤ)∈_ ∧ (row k j:ℤ)∈_
    simp only [Finset.mem_Icc]
    dsimp [k] at *
    omega
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_product,Int.card_Icc,Int.card_Icc] at bound
  have ar (x : ℤ) : x+5+1-(x-5)=11 := by omega
  simp only [ar] at bound
  norm_num at bound
  exact bound

private theorem nearest {k c : ℕ} (hc : c<k) (safe : c∉rims k) {x : ℝ} (close : |x-c|≤3) :
    ∃ u : ℕ,u+2<k ∧ |x-u|≤1/2 := by
  have left : 6≤c := by
    by_contra! h
    exact safe (Finset.mem_union_left _ (Finset.mem_range.mpr h))
  have right : 6≤k-1-c := by
    by_contra! h
    apply safe
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k-1-c,Finset.mem_range.mpr h,by omega⟩)
  have er := abs_sub_round x
  have lohi := abs_le.mp er
  have xc := abs_le.mp close
  have low : 0≤round x := by
    have : (0:ℝ)≤(round x:ℤ) := by linarith [show (6:ℝ)≤c by exact_mod_cast left]
    exact_mod_cast this
  have upp : round x+2<(k:ℤ) := by
    have : (round x:ℝ)+2<k := by linarith [show (c:ℝ)+6<k by exact_mod_cast (by omega : c+6<k)]
    exact_mod_cast this
  refine ⟨(round x).toNat,by omega,?_⟩
  have eqn : ((round x).toNat : ℝ)=(round x:ℤ) := by exact_mod_cast Int.toNat_of_nonneg low
  rwa [eqn]

theorem cover {n} {p : Fin n→Point} (h : boxes p) {i : Fin n} (inner : i∉boundary n)
    (z : ℂ) (dist : ‖z-zpoint (p i)‖≤2) : ∃ j,‖zpoint (p j)-z‖≤1 := by
  let k:=side n
  have safe : col k i∉rims k ∧ row k i∉rims k := by simpa [boundary,k,not_or] using inner
  have boundre := (Complex.abs_re_le_norm (z-zpoint (p i))).trans dist
  have boundim := (Complex.abs_im_le_norm (z-zpoint (p i))).trans dist
  change |z.re-(p i).1|≤2 at boundre
  change |z.im-(p i).2|≤2 at boundim
  have bx₀ : |(p i).1-col k i|≤1/16 := (h i).1
  have by₀ : |(p i).2-row k i|≤1/16 := (h i).2
  obtain ⟨c,hc,xc⟩ := nearest (limits i).1 safe.1 (x:=z.re) (by
    exact le_trans (abs_sub_le z.re (p i).1 (col k i)) (by linarith only [boundre,bx₀]))
  obtain ⟨r,hr,yr⟩ := nearest (limits i).2 safe.2 (x:=z.im) (by
    exact le_trans (abs_sub_le z.im (p i).2 (row k i)) (by linarith only [boundim,by₀]))
  have full : r*k+c<n := by
    have low := Nat.sqrt_le n
    change r+2<n.sqrt+1 at hr
    change c+2<n.sqrt+1 at hc
    change r*(n.sqrt+1)+c<n
    have x : r+2≤n.sqrt := by omega
    have y : c < n.sqrt+1 := by omega
    have lead := Nat.mul_le_mul_right (n.sqrt+1) x
    nlinarith only [low,lead,y]
  let j : Fin n := ⟨r*k+c,full⟩
  have cj : col k j=c := by simpa [col,j,Nat.add_mod] using Nat.mod_eq_of_lt (by omega : c<k)
  have rj : row k j=r := by
    change (r*k+c)/k=r
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (side_pos n),Nat.div_eq_of_lt (by omega : c<k),Nat.zero_add]
  obtain ⟨jr,jy⟩ := h j
  change |(p j).1-col k j|≤_ at jr
  change |(p j).2-row k j|≤_ at jy
  rw [cj] at jr;rw [rj] at jy
  have bx : |(p j).1-z.re|≤1/16+1/2 := (abs_sub_le (p j).1 (c:ℝ) z.re).trans (add_le_add jr (by rwa [abs_sub_comm (c:ℝ) z.re]))
  have byy : |(p j).2-z.im|≤1/16+1/2 := (abs_sub_le (p j).2 (r:ℝ) z.im).trans (add_le_add jy (by rwa [abs_sub_comm (r:ℝ) z.im]))
  refine ⟨j,?_⟩
  have bx2 := sq_le_sq₀ (abs_nonneg ((p j).1-z.re)) (show 0≤(1:ℝ)/16+1/2 by norm_num)
  have by2 := sq_le_sq₀ (abs_nonneg ((p j).2-z.im)) (show 0≤(1:ℝ)/16+1/2 by norm_num)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Complex.sq_norm,Complex.normSq_apply]
  change ((p j).1-z.re)*((p j).1-z.re)+((p j).2-z.im)*((p j).2-z.im)≤1^2
  have x2:=bx2.mpr bx
  have y2:=by2.mpr byy
  rw [sq_abs] at x2 y2
  nlinarith only [x2,y2]

theorem nearby {n} {p : Fin n→Point} (h : boxes p) (i j : Fin n) (bound : ‖zpoint (p j)-zpoint (p i)‖<4) :
    j∈near n i := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have a := (Complex.abs_re_le_norm (zpoint (p j)-zpoint (p i))).trans_lt bound
  have b := (Complex.abs_im_le_norm (zpoint (p j)-zpoint (p i))).trans_lt bound
  have go (a b : ℝ) (c d : ℕ) (p : |a-c|≤1/16) (q : |b-d|≤1/16) (u : |a-b|<4) : |(c:ℤ)-d|≤5 := by
    rw [abs_le] at p q ⊢
    rw [abs_lt] at u
    constructor
    · exact_mod_cast (by linarith only [p.2,q.1,u.1] : (-5:ℝ)≤c-d)
    · exact_mod_cast (by linarith only [p.1,q.2,u.2] : (c:ℝ)-d≤5)
  exact ⟨go _ _ _ _ (h j).1 (h i).1 a,go _ _ _ _ (h j).2 (h i).2 b⟩

end MostLikelyDelaunay.CountingGrid
