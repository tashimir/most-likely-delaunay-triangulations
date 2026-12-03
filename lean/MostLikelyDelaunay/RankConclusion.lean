-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankNeighborhood
import MostLikelyDelaunay.RankEndpoint

namespace MostLikelyDelaunay.RankConclusion
open RationalMode TieWitness TypeMaximum Reduction TypeClassifier
open RankPerturb RankTypes RankGeometry MeasureTheory LineDensity Set
open scoped Topology RankOrbit

def MeasuresRank {n : ℕ} (a : Vector (n+n)) (linear : ℝ) : Prop :=
  let F := Fallback.faces n
  let p := RationalMode.prob a
  classify (sites a)=some F ∧ ConvexPosition (sites a) ∧
  (n-1).factorial ≤ 2*Nat.card {T : Faces n // Fallback.Valid T ∧ p F<p T} ∧
  p F < Real.exp (-(n:ℝ)*Real.log n + linear*n)*optimum p ∧
  optimum p < 3/((n-1).factorial:ℝ)

private theorem valid_pos {n} {a : Vector (n+n)} {T : Faces n}
    (pos : 0<RationalMode.prob a T) : Fallback.Valid T := by
  by_contra bad
  have empty : TieWitness.event T=∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun x h=>bad (Fallback.valid_observed (sites x) h)
  simp [RationalMode.prob,empty] at pos

theorem aggregate {n : ℕ} (hn : 3≤n) {a : Vector (n+n)} {C : ℝ} (cp : 0<C) {S : Faces n}
    (read : classify (sites a)=some (Fallback.faces n))
    (count : (n-1).factorial≤2*Nat.card (Orbit S))
    (scores : ∀ T∈Orbit S, RationalMode.prob a (Fallback.faces n)<RationalMode.prob a T ∧
      RationalMode.prob a (Fallback.faces n)<(6*(16*C)^n/(n-1).factorial)*RationalMode.prob a T)
    (cap : ∀ T,RationalMode.prob a T<3/((n-1).factorial:ℝ)) :
    MeasuresRank a (1+Real.log (192*C)) := by
  classical
  let p := RationalMode.prob a
  let F := Fallback.faces n
  have positive (T) (h : T∈Orbit S) : 0<p T :=
    (show 0≤p F from measureReal_nonneg).trans_lt (scores T h).1
  let f (t : Orbit S) : {T : Faces n // Fallback.Valid T ∧ p F<p T} :=
    ⟨t.val,valid_pos (positive _ t.property),(scores _ t.property).1⟩
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Subtype.mk.inj h)
  have card := Nat.card_le_card_of_injective f inj
  have sMem : S∈Orbit S := MulAction.mem_orbit_self S
  have sValid := (mem_types _).2 (valid_pos (positive S sMem))
  have modal : p S ≤ optimum p := Finset.le_sup' p sValid
  have ex := CountingComparison.exponential_ratio cp (n:=n) (by omega)
  obtain ⟨t,_,attains⟩:=(types n).exists_mem_eq_sup' (nonempty_types n) p
  refine ⟨read,RankGaussian.boundary_convex (RankParabola.all_boundary hn) read,
    count.trans (Nat.mul_le_mul_left 2 card),?_,?_⟩
  · exact (scores S sMem).2.trans_le ((mul_le_mul_of_nonneg_right ex (positive S sMem).le).trans
      (mul_le_mul_of_nonneg_left modal (Real.exp_pos _).le))
  · change (types n).sup' _ p < _
    rw [attains]
    exact cap t

def rationalCoordinates (n : ℕ) : Fin (n+n) → ℚ :=
  Fin.append (fun i : Fin n=>((i.val:ℚ)+1)/(n.factorial:ℚ)^3)
    (fun i : Fin n=>((i.val:ℚ)+1)^2/(n.factorial:ℚ)^3)

theorem rational_means (n : ℕ) : (fun i=>((rationalCoordinates n i:ℚ):ℝ))=means n := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
    simp only [rationalCoordinates,means,Fin.append_left,Fin.append_right,Rat.cast_div,
      Rat.cast_pow,Rat.cast_add,Rat.cast_one,Rat.cast_natCast]

end MostLikelyDelaunay.RankConclusion
