-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.StabilityFaces
import MostLikelyDelaunay.CompletionTheorem

namespace MostLikelyDelaunay.StabilityGuards
open IncirclePolynomial StabilityFaces

theorem sides {a b u : Point} (ab : a≠b) {p : L→Point}
    (inside : u∈interior (convexHull ℝ (Set.range p))) (onLine : orient a b u=0) :
    (∃ i,orient a b (p i)<0) ∧ (∃ i,0<orient a b (p i)) := by
  let f (t : ℝ) : Point := (u.1-t*(b.2-a.2),u.2+t*(b.1-a.1))
  have path : Continuous f := by dsimp [f]; fun_prop
  have atZero : (0:ℝ)∈ f ⁻¹' interior (convexHull ℝ (Set.range p)) := by simpa [f] using inside
  obtain ⟨ε,hε,ball⟩:=Metric.isOpen_iff.mp (isOpen_interior.preimage path) 0 atZero
  have disk (t : ℝ) (near : |t|<ε) : f t∈convexHull ℝ (Set.range p) := by
    apply interior_subset
    exact ball (by simpa [Real.dist_eq] using near)
  have sep : 0<(b.2-a.2)^2+(b.1-a.1)^2 := by
    rcases ne_or_eq (b.2-a.2) 0 with ne|z
    · positivity
    · have ne : b.1-a.1≠0 := fun h => ab (Prod.ext (sub_eq_zero.mp h).symm (sub_eq_zero.mp z).symm)
      positivity
  have sign (t : ℝ) : orient a b (f t)=t*((b.2-a.2)^2+(b.1-a.1)^2) := by
    unfold orient at *; dsimp [f]; linear_combination onLine
  have lin (x y : Point) (r s : ℝ) (one : r+s=1) :
      orient a b (r • x + s • y)=r*orient a b x+s*orient a b y := by
    simp only [orient,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (a.1*b.2-a.2*b.1)*(-one)
  have pos : 0<ε/2 := by linarith
  have near : |ε/2|<ε := by rw [abs_of_pos pos]; linarith
  constructor
  · by_contra! h
    have cv : Convex ℝ {x : Point | 0≤orient a b x} := by
      intro x hx y hy r s hr hs h1
      change 0≤orient a b (r • x+s • y)
      rw [lin x y r s h1];exact add_nonneg (mul_nonneg hr hx) (mul_nonneg hs hy)
    have all := convexHull_min (s:=Set.range p) (t:={x : Point | 0≤orient a b x})
      (by rintro _ ⟨i,rfl⟩; exact h i) cv
    have no : 0≤orient a b (f (-(ε/2))) := all (disk _ (by simpa only [abs_neg] using near))
    rw [sign] at no
    exact (mul_neg_of_neg_of_pos (neg_neg_of_pos pos) sep).not_ge no
  · by_contra! h
    have cv : Convex ℝ {x : Point | orient a b x≤0} := by
      intro x hx y hy r s hr hs h1
      change orient a b (r • x+s • y)≤0
      rw [lin x y r s h1];exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr hx) (mul_nonpos_of_nonneg_of_nonpos hs hy)
    have all := convexHull_min (s:=Set.range p) (t:={x : Point | orient a b x≤0})
      (by rintro _ ⟨i,rfl⟩; exact h i) cv
    have no : orient a b (f (ε/2))≤0 := all (disk _ near)
    rw [sign] at no
    exact (mul_pos pos sep).not_ge no

private theorem factor {a b c : Point} (ab : a≠b) (ac : a≠c) (bc : b≠c) (col : orient a b c=0) :
    ∃ K : ℝ, K≠0 ∧ ∀ x,incircle a b c x=K*orient a b x := by
  have par : ∃ t : ℝ,c.1=a.1+t*(b.1-a.1) ∧ c.2=a.2+t*(b.2-a.2) := by
    unfold orient at col
    by_cases hx : b.1-a.1=0
    · have hy : b.2-a.2≠0 := fun z => ab (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp z).symm)
      rw [hx,zero_mul,zero_sub,neg_eq_zero] at col
      refine ⟨(c.2-a.2)/(b.2-a.2),?_,?_⟩
      · rw [hx,mul_zero,add_zero,sub_eq_zero.mp ((mul_eq_zero.mp col).resolve_left hy)]
      · field_simp; ring
    · refine ⟨(c.1-a.1)/(b.1-a.1),?_,?_⟩
      · field_simp; ring
      · field_simp; linarith only [col]
  obtain ⟨t,hx,hy⟩:=par
  have t0 : t≠0 := by rintro rfl; apply ac; exact Prod.ext (by simpa using hx.symm) (by simpa using hy.symm)
  have t1 : t-1≠0 := by
    intro h; have ht:=sub_eq_zero.mp h; subst t; apply bc; exact Prod.ext (by simpa using hx.symm) (by simpa using hy.symm)
  have sep : 0<(b.2-a.2)^2+(b.1-a.1)^2 := by
    rcases ne_or_eq (b.2-a.2) 0 with ne|z
    · positivity
    · have ne : b.1-a.1≠0 := fun h => ab (Prod.ext (sub_eq_zero.mp h).symm (sub_eq_zero.mp z).symm)
      positivity
  refine ⟨t*(t-1)*((b.2-a.2)^2+(b.1-a.1)^2),mul_ne_zero (mul_ne_zero t0 t1) sep.ne',?_⟩
  intro x
  unfold incircle normSq orient
  rw [hx,hy];ring

theorem opposed_of_triangular (p : L→Point) (inj : Function.Injective p) {A B C : Point}
    (triangle : orient A B C≠0)
    (inside : ∀ i,p i∉({A,B,C} : Set Point) → p i∈interior (convexHull ℝ (Set.range p))) : Opposed p := by
  intro a b c ab ac bc col
  have ab' := inj.ne ab
  have ac' := inj.ne ac
  have bc' := inj.ne bc
  have nonGuard : p a∉({A,B,C} : Set Point) ∨ p b∉({A,B,C} : Set Point) ∨ p c∉({A,B,C} : Set Point) := by
    by_contra! h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    change orient (p a) (p b) (p c)=0 at col
    rcases h with ⟨h,k,l⟩
    rcases h with h|h|h <;> rcases k with k|k|k <;> rcases l with l|l|l <;>
      simp only [h,k,l] at ab' ac' bc' col <;>
      first | contradiction | (apply triangle; unfold orient at *; first | linear_combination col | linear_combination -col)
  obtain ⟨u,insideU,onLine⟩ : ∃ u,u∈interior (convexHull ℝ (Set.range p)) ∧ orient (p a) (p b) u=0 := by
    rcases nonGuard with h|h|h
    · exact ⟨_,inside a h,by simp [orient]⟩
    · exact ⟨_,inside b h,by unfold orient; ring⟩
    · exact ⟨_,inside c h,col⟩
  obtain ⟨⟨j,down⟩,⟨k,up⟩⟩:=sides ab' insideU onLine
  obtain ⟨K,ne,eq⟩:=factor ab' ac' bc' col
  change ∃ i l,incircle (p a) (p b) (p c) (p i)<0 ∧ 0 < incircle (p a) (p b) (p c) (p l)
  rcases lt_or_gt_of_ne ne with neg|pos
  · exact ⟨k,j,eq _ ▸ mul_neg_of_neg_of_pos neg up,eq _ ▸ mul_pos_of_neg_of_neg neg down⟩
  · exact ⟨j,k,eq _ ▸ mul_neg_of_pos_of_neg pos down,eq _ ▸ mul_pos pos up⟩

end MostLikelyDelaunay.StabilityGuards
