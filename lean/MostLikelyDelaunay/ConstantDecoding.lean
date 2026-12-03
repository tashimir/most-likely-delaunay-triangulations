-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.Score
import MostLikelyDelaunay.Pattern

open scoped BigOperators Sym2

namespace MostLikelyDelaunay.ConstantDecoding

variable {V E : Type*} [Fintype E] [DecidableEq V]
open Pattern

structure Incidence (G : SimpleGraph V) (l r : E → V) : Prop where
  adjacent : ∀ e, G.Adj (l e) (r e)
  injective : Function.Injective (fun e => s(l e,r e))
  covers : ∀ {u v}, G.Adj u v → ∃ e, s(l e,r e) = s(u,v)
  cubic : ∀ v, (Finset.univ.filter fun e => l e = v).card +
    (Finset.univ.filter fun e => r e = v).card = 3

private def indicator (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

def phase (S : Finset V) (v : V) : Bool := decide (v ∈ S)

private theorem endpoints (G : SimpleGraph V) (l r : E → V) (H : Incidence G l r)
    (S : Finset V) :
    (∑ e, indicator S (l e)) + (∑ e, indicator S (r e)) = 3*(S.card : ℝ) := by
  classical
  have count : (Finset.univ.filter fun e => l e ∈ S).card +
        (Finset.univ.filter fun e => r e ∈ S).card = 3*S.card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ S l,
        ← Finset.sum_card_fiberwise_eq_card_filter Finset.univ S r, ← Finset.sum_add_distrib]
    simp [H.cubic, Nat.mul_comm]
  have rep (f : E → V) : (∑ e, indicator S (f e)) =
      ((Finset.univ.filter fun e => f e ∈ S).card : ℝ) := by
    simp [indicator]
  rw [rep l, rep r]
  exact_mod_cast count

private theorem internal_card (G : SimpleGraph V) (l r : E → V) (H : Incidence G l r)
    (S : Finset V) :
    (∑ e, indicator S (l e) * indicator S (r e)) = ((Score.internalEdges G S).card : ℝ) := by
  classical
  let F := Finset.univ.filter fun e => l e ∈ S ∧ r e ∈ S
  have image : F.image (fun e => s(l e,r e)) = Score.internalEdges G S := by
    ext e
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (Score.pair_mem_internalEdges_iff ..).mpr ⟨(Finset.mem_filter.mp hx).2, H.adjacent x⟩
    · induction e using Sym2.inductionOn with
      | _ u v =>
        intro h
        obtain ⟨_,hadj⟩ := (Score.pair_mem_internalEdges_iff ..).mp h
        obtain ⟨x,hx⟩ := H.covers hadj
        rw [← hx] at h
        exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Score.pair_mem_internalEdges_iff ..).mp h).1⟩,hx⟩
  have eq := Finset.card_image_of_injective F H.injective
  rw [image] at eq
  rw [eq]
  calc
    _ = ∑ e : E, if l e ∈ S ∧ r e ∈ S then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases hl : l e ∈ S <;> by_cases hr : r e ∈ S <;> simp [indicator,hl,hr]
    _ = _ := by simp [F]

noncomputable def bestSign (x : ℝ) : Bool := decide (0 ≤ x)

private theorem sign_best (x : ℝ) : signOf (bestSign x) * x = |x| := by
  by_cases h : 0 ≤ x <;> simp [bestSign, signOf, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]

private theorem sign_upper (b : Bool) (x : ℝ) : signOf b * x ≤ |x| := by
  cases b <;> simp only [signOf, Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul]
  · exact neg_le_abs _
  · exact le_abs_self _

def edgeTerm (l r : E → V) (b c : ℝ) (S : Finset V) (e : E) : ℝ :=
  b*signOf (phase S (l e)) - c*signOf (phase S (r e))

noncomputable def optimal (l r : E → V) (b c : ℝ) (S : Finset V) (e : E) : Bool :=
  bestSign (edgeTerm l r b c S e)

noncomputable def energy (l r : E → V) (b c M : ℝ) (S : Finset V) (x : E → Bool) : ℝ :=
  (∑ e, signOf (x e)*edgeTerm l r b c S e) - 2*M*S.card

theorem energy_le_optimal (l r : E → V) (b c M : ℝ) (S : Finset V) (x : E → Bool) :
    energy l r b c M S x ≤ energy l r b c M S (optimal l r b c S) := by
  unfold energy optimal
  simp_rw [sign_best]
  exact sub_le_sub_right (Finset.sum_le_sum fun e _ => sign_upper (x e) _) _

omit [Fintype E] in
private theorem abs_term (l r : E → V) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (S : Finset V)
    (e : E) :
    |edgeTerm l r b c S e| = |b-c| + 2*min b c*
      (indicator S (l e) + indicator S (r e) - 2*(indicator S (l e)*indicator S (r e))) := by
  have opposite : b+c = |b-c| + 2*min b c := by
    rcases le_total b c with h|h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have same : |-b+c| = |b-c| := by rw [show -b+c = -(b-c) by ring, abs_neg]
  by_cases hl : l e ∈ S <;> by_cases hr : r e ∈ S <;>
    simp [edgeTerm,phase,signOf,indicator,hl,hr] <;> norm_num <;>
    first | exact opposite | exact same | (rw [abs_of_nonneg (add_nonneg hb hc)]; exact opposite) |
      (rw [abs_of_nonpos (by linarith)]; linarith [opposite])

theorem optimal_energy (G : SimpleGraph V) (l r : E → V) (H : Incidence G l r)
    {b c M : ℝ} (hb : 0 < b) (hc : 0 < c) (S : Finset V) :
    energy l r b c M S (optimal l r b c S) =
      Fintype.card E * |b-c| + 4*(min b c)*Score.score G (3/2-M/(2*min b c)) S := by
  have hw := lt_min hb hc
  unfold energy optimal
  simp_rw [sign_best, abs_term l r hb.le hc.le, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [endpoints G l r H, internal_card G l r H]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Score.score]
  field_simp
  ring

theorem gap [Fintype V] (G : SimpleGraph V) (l r : E → V) (H : Incidence G l r)
    (p : Finset V → (E → Bool) → ℝ) {b c M baseline R : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hlo : 7/5 * min b c ≤ M) (hhi : M ≤ 13/5 * min b c)
    (approx : ∀ S x, |p S x - (baseline + energy l r b c M S x)| ≤ R)
    {S T : Finset V} (bad : ¬ Score.MaximumIndependent G S) (best : Score.MaximumIndependent G T)
    (x : E → Bool) :
    p S x + (4*min b c/5 - 2*R) ≤ p T (optimal l r b c T) := by
  let w := min b c
  have hw : 0 < w := lt_min hb hc
  have lo : (1:ℝ)/5 ≤ 3/2-M/(2*w) := by
    have := (div_le_iff₀ (by positivity : 0 < 2*w)).mpr (show M ≤ (13/10)*(2*w) by linarith)
    linarith
  have hi : 3/2-M/(2*w) ≤ (4:ℝ)/5 := by
    have := (le_div_iff₀ (by positivity : 0 < 2*w)).mpr (show 7/10*(2*w) ≤ M by linarith)
    linarith
  have scoregap := Score.gap_to_every_maximum G lo hi bad best
  have scaled := mul_le_mul_of_nonneg_left scoregap (by positivity : 0 ≤ 4*w)
  have h1 := (abs_le.mp (approx S x)).2
  have h2 := (abs_le.mp (approx T (optimal l r b c T))).1
  have hbase := energy_le_optimal l r b c M S x
  rw [optimal_energy G l r H hb hc] at hbase h2
  change _ ≤ M at hlo
  dsimp [w] at scaled
  linarith

end MostLikelyDelaunay.ConstantDecoding
