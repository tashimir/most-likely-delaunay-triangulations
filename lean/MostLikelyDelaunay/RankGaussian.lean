-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankWalk
import MostLikelyDelaunay.Fallback

namespace MostLikelyDelaunay.RankGaussian
open MeasureTheory ProbabilityTheory Reduction TypeClassifier RankLaw RankOrbit
open RankGeometry RankTypes RankIncidence StabilityFaces
open IncirclePolynomial (orient)

theorem count_for_input {n : ℕ} {p : Fin n→Point} {F : Faces n} (hn : 3≤n)
    (hx : Function.Injective (fun i=>(p i).1)) (h : classify p=some F) :
    (n-1).factorial≤2*Nat.card (Orbit F) :=by
  obtain ⟨u,v,b⟩:=RankBoundary.exists_edge h hn hx
  have orb:=orbit_bound b (RankWalk.connected h b) (two_boundary_neighbours h)
  cases n with
  | zero=>omega
  | succ n=>
    simp only [Nat.factorial_succ] at orb
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    change (n+1)*n.factorial ≤ (n+1)*(2*Nat.card (Orbit F))
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using orb

theorem count_for_positive {n : ℕ} (hn : 3≤n) {F : Faces n} (positive : 0<prob F) :
    (n-1).factorial≤2*Nat.card (Orbit F) :=by
  let μ:=(law n).prod (law n)
  have nonzero : μ (event F)≠0 :=by
    intro e
    change 0<(μ (event F)).toReal at positive
    simp [e] at positive
  have genericX : ∀ᵐ z∂μ,Function.Injective z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (injective_ae n)
  obtain ⟨z,hz,hx⟩:=Measure.exists_mem_of_measure_ne_zero_of_ae nonzero (ae_restrict_of_ae genericX)
  exact count_for_input hn hx hz

theorem universal {n : ℕ} (hn : 3≤n) (F : Faces n) :
    prob F≤2/((n-1).factorial:ℝ) :=by
  by_cases h:0<prob F
  · have orbit : ((n-1).factorial:ℝ)≤2*(Nat.card (Orbit F):ℝ) :=by exact_mod_cast count_for_positive hn h
    have bound:=probability_times_orbit_le F
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [bound,mul_le_mul_of_nonneg_left orbit h.le]
  · exact (le_of_not_gt h).trans (by positivity)

private theorem orient_linear (a b x y : Point) (s t : ℝ) (sum:s+t=1) :
    orient a b (s • x+t • y)=s*orient a b x+t*orient a b y :=by
  have tEq:t=1-s :=by linarith
  rw [tEq]
  simp [orient]
  ring

private theorem convexCap (a b v : Point) (zero:orient a b v=0) :
    Convex ℝ (insert v {x | 0<orient a b x}) :=by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy s t hs ht sum
  rcases hx with rfl|positiveX <;> rcases hy with rfl|positiveY
  · exact Or.inl (by rw [←add_smul,sum,one_smul])
  · apply Or.inr
    change 0<orient a b _
    rw [orient_linear _ _ _ _ _ _ sum,zero, mul_zero,zero_add]
    exact mul_pos ht positiveY
  · apply Or.inr
    change 0<orient a b _
    rw [orient_linear _ _ _ _ _ _ sum,zero, mul_zero,add_zero]
    exact mul_pos hs positiveX
  · apply Or.inr
    change 0<orient a b _
    rw [orient_linear _ _ _ _ _ _ sum]
    exact add_pos (mul_pos hs positiveX) (mul_pos ht positiveY)

private theorem outside {n} {p : Fin n→Point} {u v : Fin n}
    (ne:p u≠p v) (a b : Point) (zu:orient a b (p u)=0) (zv:orient a b (p v)=0)
    (pos:∀ j,j≠u→j≠v→0<orient a b (p j)) : p u∉convexHull ℝ (others p u) :=by
  have cap:=convexCap a b (p v) zv
  have inc: others p u ⊆ insert (p v) {x | 0<orient a b x} :=by
    rintro _ ⟨j,ju,rfl⟩
    by_cases eqn:j=v
    · exact Or.inl (congrArg p eqn)
    · exact Or.inr (pos j ju eqn)
  have includes:=convexHull_min inc cap
  intro hit
  exact (includes hit).elim ne (fun e=>by change 0<orient a b (p u) at e;linarith)

theorem boundary_convex {n : ℕ} {F : Faces n} (all : ∀ u,∃ v,boundary F u v)
    {p : Fin n→Point} (h : classify p=some F) : ConvexPosition p :=by
  have gen:=(sites_of_face h).1.1
  intro u
  obtain ⟨v,hull⟩:=all u
  obtain ⟨w,face,_⟩:=hull.2
  obtain ⟨uv,uw,vw⟩:=distinct_of_third h face
  have ne:p u≠p v :=by
    intro eqn
    have orientNZ:=gen u v w uv uw vw
    simp [area,eqn,orient] at orientNZ
  have orig:orient (p u) (p v) (p u)=0 :=by simp [orient]
  have endpt:orient (p u) (p v) (p v)=0 :=by unfold orient;ring
  rcases supporting h hull with left|right
  · exact outside ne _ _ orig endpt (fun j ju jv=>lt_of_le_of_ne (left j) (gen _ _ _ uv ju.symm jv.symm).symm)
  · apply outside ne (p v) (p u)
    · exact (area_swap p u v u).trans (by rw [show area p u v u=0 from orig,neg_zero])
    · exact (area_swap p u v v).trans (by rw [show area p u v v=0 from endpt,neg_zero])
    · intro j ju jv
      change 0<area p v u j
      rw [area_swap]
      exact neg_pos.mpr (lt_of_le_of_ne (right j) (gen _ _ _ uv ju.symm jv.symm))

theorem upper_convex {n : ℕ} (hn : 3≤n) {F : Faces n} (all : ∀ u,∃ v,boundary F u v) :
    prob F ≤ (2*16^n)/((n.factorial:ℝ)*(n-1).factorial) :=by
  by_cases h:0<prob F
  · have orbit : ((n-1).factorial:ℝ)≤2*(Nat.card (Orbit F):ℝ) :=by exact_mod_cast count_for_positive hn h
    have bound:=convex_probability_times_orbit F (fun _ e=>boundary_convex all e)
    have d : (0:ℝ)<n.factorial :=by positivity
    have bound':=(le_div_iff₀ d).mp bound
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [bound',mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left orbit h.le) d.le]
  · exact (le_of_not_gt h).trans (by positivity)

end MostLikelyDelaunay.RankGaussian
