-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.GridCurves
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp

namespace MostLikelyDelaunay.GuardTriangle

open IncirclePolynomial

inductive Corner
  | left | right | top

def lower (H : ℚ) : Corner → GridCurves.Point
  | .left  => (-6*(H+1),-4*(H+1))
  | .right => (5*(H+1),-4*(H+1))
  | .top   => (-(H+1),6*(H+1))

def upper (H : ℚ) : Corner → GridCurves.Point
  | .left  => (-5*(H+1),-3*(H+1))
  | .right => (6*(H+1),-3*(H+1))
  | .top   => (H+1,7*(H+1))

def InBox (H : ℚ) (c : Corner) (p : Point) : Prop :=
  ((lower H c).1 : ℝ) < p.1 ∧ p.1 < ((upper H c).1 : ℝ) ∧
  ((lower H c).2 : ℝ) < p.2 ∧ p.2 < ((upper H c).2 : ℝ)

def InSquare (H : ℝ) (p : Point) : Prop := -H ≤ p.1 ∧ p.1 ≤ H ∧ -H ≤ p.2 ∧ p.2 ≤ H

theorem box_widths {H : ℚ} (hz : 0 ≤ H) (c : Corner) :
    (lower H c).1 < (upper H c).1 ∧ (lower H c).2 < (upper H c).2 := by
  cases c <;> dsimp [lower,upper] <;> constructor <;> linarith

theorem outside {H : ℚ} (hz : 0 ≤ H) (c : Corner) (p : Point) (box : InBox H c p) :
    ¬ InSquare H p := by
  have h₀ : (0:ℝ) ≤ H := by exact_mod_cast hz
  intro h
  rcases h with ⟨l₁,u₁,l₂,u₂⟩
  cases c <;> simp [InBox,lower,upper] at box <;> rcases box with ⟨xlo,xhi,ylo,yhi⟩
    <;> linarith

private theorem robust {R : ℝ} (hR : 0 < R) (a b c p : Point)
    (ha : -6*R < a.1 ∧ a.1 < -5*R ∧ -4*R < a.2 ∧ a.2 < -3*R)
    (hb : 5*R < b.1 ∧ b.1 < 6*R ∧ -4*R < b.2 ∧ b.2 < -3*R)
    (hc : -R < c.1 ∧ c.1 < R ∧ 6*R < c.2 ∧ c.2 < 7*R)
    (hp : InSquare R p) :
    0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p := by
  rcases ha with ⟨a₁,a₂,a₃,a₄⟩
  rcases hb with ⟨b₁,b₂,b₃,b₄⟩
  rcases hc with ⟨c₁,c₂,c₃,c₄⟩
  rcases hp with ⟨p₁,p₂,p₃,p₄⟩
  have ablo : (10*R)*(2*R) ≤ (b.1-a.1)*(p.2-a.2) :=
    mul_le_mul (by linarith only [a₂,b₁]) (by linarith only [p₃,a₄]) (by linarith only [hR])
      (by linarith only [a₂,b₁,hR])
  have abhi : (b.2-a.2)*(p.1-a.1) ≤ R*(7*R) :=
    mul_le_mul (by linarith only [a₃,b₄]) (by linarith only [a₁,p₂])
      (by linarith only [a₂,p₁,hR]) hR.le
  have bclo : (9*R)*(4*R) ≤ (c.2-b.2)*(b.1-p.1) :=
    mul_le_mul (by linarith only [c₃,b₄]) (by linarith only [b₁,p₂])
      (by linarith only [hR]) (by linarith only [c₃,b₄,hR])
  have bchi : (b.1-c.1)*(p.2-b.2) ≤ (7*R)*(5*R) :=
    mul_le_mul (by linarith only [b₂,c₁]) (by linarith only [p₄,b₃])
      (by linarith only [p₃,b₄,hR]) (by linarith only [hR])
  have calo : (4*R)*(9*R) ≤ (p.1-a.1)*(c.2-a.2) :=
    mul_le_mul (by linarith only [p₁,a₂]) (by linarith only [c₃,a₄])
      (by linarith only [hR]) (by linarith only [p₁,a₂,hR])
  have cahi : (p.2-a.2)*(c.1-a.1) ≤ (5*R)*(7*R) :=
    mul_le_mul (by linarith only [p₄,a₃]) (by linarith only [c₂,a₁])
      (by linarith only [c₁,a₂,hR]) (by linarith only [hR])
  have pos := mul_pos hR hR
  unfold orient
  exact ⟨by linarith only [ablo,abhi,pos], by linarith only [bclo,bchi,pos],
    by linarith only [calo,cahi,pos]⟩

theorem encloses {H : ℚ} (hz : 0 ≤ H) (a b c p : Point)
    (ha : InBox H .left a) (hb : InBox H .right b) (hc : InBox H .top c)
    (hp : InSquare H p) : 0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p := by
  have hr : (0:ℝ) ≤ H := by exact_mod_cast hz
  apply robust (R := (H:ℝ)+1) (by linarith) a b c p
  · simpa [InBox,lower,upper] using ha
  · simpa [InBox,lower,upper] using hb
  · simpa [InBox,lower,upper] using hc
  · rcases hp with ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem barycentric (a b c p : Point) (h : 0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p) :
    0 < orient a b c ∧ ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α+β+γ = 1 ∧
      α*a.1+β*b.1+γ*c.1 = p.1 ∧ α*a.2+β*b.2+γ*c.2 = p.2 := by
  have total : orient b c p + orient c a p + orient a b p = orient a b c := by unfold orient; ring
  obtain ⟨hp,hq,hr⟩ := h
  have denom : 0 < orient a b c := by linarith only [hp,hq,hr,total]
  refine ⟨denom,orient b c p/orient a b c,orient c a p/orient a b c,orient a b p/orient a b c,
    div_pos hq denom,div_pos hr denom,div_pos hp denom,?_,?_,?_⟩
  · rw [← add_div,← add_div,total,div_self denom.ne']
  · field_simp [denom.ne']
    unfold orient
    ring
  · field_simp [denom.ne']
    unfold orient
    ring

private theorem mem_triangle (a b c p : Point)
    (h : 0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p) :
    p ∈ convexHull ℝ ({a,b,c} : Set Point) := by
  obtain ⟨_,α,β,γ,hα,hβ,hγ,tot,px,py⟩ := barycentric a b c p h
  let K := convexHull ℝ ({a,b,c} : Set Point)
  have ha : a ∈ K := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ K := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ K := subset_convexHull ℝ _ (by simp)
  have conv : Convex ℝ K := convex_convexHull ℝ _
  have d0 : 0 < β+γ := add_pos hβ hγ
  have unit : β/(β+γ) + γ/(β+γ) = 1 := by rw [← add_div,div_self d0.ne']
  have edge := conv hb hc (div_pos hβ d0).le (div_pos hγ d0).le unit
  have inside := conv ha edge hα.le d0.le (by linarith only [tot] : α + (β+γ) = 1)
  have mix (x y : ℝ) : (β+γ)*(β/(β+γ)*x+γ/(β+γ)*y)=β*x+γ*y := by
    field_simp [d0.ne']
  convert inside using 2
  apply Prod.ext
  · change p.1 = α*a.1 + (β+γ)*(β/(β+γ)*b.1+γ/(β+γ)*c.1)
    rw [mix]; linarith only [px]
  · change p.2 = α*a.2 + (β+γ)*(β/(β+γ)*b.2+γ/(β+γ)*c.2)
    rw [mix]; linarith only [py]

theorem interior_hull {H : ℚ} (hz : 0 ≤ H) (a b c p : Point)
    (ha : InBox H .left a) (hb : InBox H .right b) (hc : InBox H .top c)
    (hp : InSquare H p) : p ∈ interior (convexHull ℝ ({a,b,c} : Set Point)) := by
  let inside : Set Point := {q | 0 < orient a b q ∧ 0 < orient b c q ∧ 0 < orient c a q}
  have cont (u v : Point) : Continuous fun q : Point => orient u v q := by
    unfold orient
    fun_prop
  have isOpen : IsOpen inside := (isOpen_lt continuous_const (cont a b)).inter
    ((isOpen_lt continuous_const (cont b c)).inter (isOpen_lt continuous_const (cont c a)))
  exact interior_maximal (fun q hq => mem_triangle a b c q hq) isOpen (encloses hz a b c p ha hb hc hp)

theorem hull_eq {H : ℚ} (hz : 0 ≤ H) (a b c : Point)
    (ha : InBox H .left a) (hb : InBox H .right b) (hc : InBox H .top c)
    (S : Set Point) (inside : ∀ p ∈ S, InSquare H p) :
    convexHull ℝ (S ∪ {a,b,c}) = convexHull ℝ ({a,b,c} : Set Point) := by
  apply le_antisymm _ (convexHull_mono Set.subset_union_right)
  apply convexHull_min _ (convex_convexHull ℝ _)
  intro p h
  rcases h with hs | hg
  · exact interior_subset (interior_hull hz a b c p ha hb hc (inside p hs))
  · exact subset_convexHull ℝ _ hg

private def magnitude (p : GridCurves.Point) := max |p.1| |p.2|

def halfWidth (centres : Finset GridCurves.Point) : ℚ :=
  (insert (0,0) centres).sup' (Finset.insert_nonempty ..) magnitude + 1

theorem halfWidth_pos (centres : Finset GridCurves.Point) : 0 < halfWidth centres := by
  have h := Finset.le_sup' (s := insert (0,0) centres) magnitude (Finset.mem_insert_self ..)
  have z : magnitude (0,0) = 0 := by norm_num [magnitude]
  rw [z] at h
  unfold halfWidth
  linarith only [h]

theorem unit_disk_covered (centres : Finset GridCurves.Point) {o : GridCurves.Point} (ho : o ∈ centres)
    (p : Point) (disk : (p.1-(o.1:ℝ))^2+(p.2-(o.2:ℝ))^2 ≤ 1) :
    InSquare (halfWidth centres) p := by
  have M : magnitude o ≤ (insert (0,0) centres).sup' (Finset.insert_nonempty ..) magnitude :=
    Finset.le_sup' magnitude (Finset.mem_insert_of_mem ho)
  have h₁ : |o.1| + 1 ≤ halfWidth centres := add_le_add_left ((le_max_left ..).trans M) 1
  have h₂ : |o.2| + 1 ≤ halfWidth centres := add_le_add_left ((le_max_right ..).trans M) 1
  obtain ⟨mx,Mx⟩ := abs_le.mp (show |o.1| ≤ halfWidth centres - 1 by linarith only [h₁])
  obtain ⟨my,My⟩ := abs_le.mp (show |o.2| ≤ halfWidth centres - 1 by linarith only [h₂])
  have lowx : -((halfWidth centres:ℝ)-1) ≤ o.1 := by exact_mod_cast mx
  have lowy : -((halfWidth centres:ℝ)-1) ≤ o.2 := by exact_mod_cast my
  have upx : (o.1:ℝ) ≤ (halfWidth centres:ℝ)-1 := by exact_mod_cast Mx
  have upy : (o.2:ℝ) ≤ (halfWidth centres:ℝ)-1 := by exact_mod_cast My
  have x := le_of_sq_le_sq (a := |p.1-(o.1:ℝ)|) (b := (1:ℝ))
    (by rw [sq_abs]; nlinarith only [disk,sq_nonneg (p.2-(o.2:ℝ))]) (by norm_num)
  have y := le_of_sq_le_sq (a := |p.2-(o.2:ℝ)|) (b := (1:ℝ))
    (by rw [sq_abs]; nlinarith only [disk,sq_nonneg (p.1-(o.1:ℝ))]) (by norm_num)
  obtain ⟨xl,xu⟩ := abs_le.mp x
  obtain ⟨yl,yu⟩ := abs_le.mp y
  exact ⟨by linarith only [lowx,xl],by linarith only [upx,xu],
    by linarith only [lowy,yl],by linarith only [upy,yu]⟩

end MostLikelyDelaunay.GuardTriangle
