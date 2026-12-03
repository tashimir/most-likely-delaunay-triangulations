-- Supports "Controlling escaping sites in the reduction for heavy-tailed laws" in the paper.
import MostLikelyDelaunay.ProbabilityCycle

namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility BarOutline VisibilityOutline CycleRecords CellRealization RouteGeometry
open DecisionCell CellTests BlockLaw CandidateScales ConstantDecoding

noncomputable def cycle (D : Bars n m) (t : ℝ) (v : Fin n) : LinearCycle (Id D v) :=
  ⟨pred,fun q => wa (kind (window D q)) t,fun _ => wb t,fun q => wc (kind (window D q)) t,fun _ => 0⟩

noncomputable def bridges (D : Bars n m) (H : GridCellContactModel.Contacts D) (u : ℝ) :
    Bridges (Sigma (Id D)) (Fin m) :=
  ⟨fun e => onEdge D H e .lower,fun e => onEdge D H e .upper,
   fun _ => wa .corner u,fun _ => wb u,fun _ => wc .corner u⟩

noncomputable def coeff (t u : ℝ) : Coefficients :=
  ⟨wa .corner t,wb t,wc .corner t,wa .corner u,wb u,wc .corner u⟩

def centreOf (D : Bars n m) (i : Sigma (Id D)) := (window D i.2).1.2

theorem edge_centre (D : Bars n m) (H : GridCellContactModel.Contacts D) (e : Fin m) (s : Side) :
    centreOf D (onEdge D H e s) = tip (corridor D e) s := by
  unfold centreOf onEdge; rw [recover]; cases s <;> rfl

theorem tip_adjacent (e : Corridor) (s : Side) : adjacent (tip e s) (bridge e) ∧ adjacent (bridge e) (tip e s) := by
  cases s
  · simp [tip,bridge,adjacent]
  · simp [tip,bridge,adjacent]
    omega

theorem uses_one (D : Bars n m) (H : GridCellContactModel.Contacts D) {q : Sigma (Id D)}
    {e f : Fin m} {s t : Side} (p : q=onEdge D H e s) (r : q=onEdge D H f t) : e=f := by
  apply H.oneBridge (centreOf D q)
  · rw [p,edge_centre]; exact (tip_adjacent ..).1
  · rw [r,edge_centre]; exact (tip_adjacent ..).1

theorem tip_unmarked (D : Bars n m) (H : GridCellContactModel.Contacts D) (e : Fin m) (s : Side) :
    (onEdge D H e s).2 ≠ marked D H (onEdge D H e s).1 := by
  intro eq
  have p := congrArg (fun i : Id D (onEdge D H e s).1 => (window D i).1.2) eq
  change centreOf D (onEdge D H e s)=(window D (marked D H (onEdge D H e s).1)).1.2 at p
  rw [edge_centre] at p
  unfold marked at p
  rw [recover] at p
  have adj := (tip_adjacent (corridor D e) s).2
  rw [p] at adj
  exact (H.designated _).2 e adj

theorem edge_kind (D : Bars n m) (H : GridCellContactModel.Contacts D) (e : Fin m) (s : Side) :
    kind (window D (onEdge D H e s).2)=.corner := by
  unfold onEdge; rw [recover]; exact tip_kind ..

theorem mark_kind (D : Bars n m) (H : GridCellContactModel.Contacts D) (v : Fin n) :
    kind (window D (marked D H v))=.straight := by
  unfold marked; rw [recover]; exact designated_kind ..

theorem layout (D : Bars n m) (H : GridCellContactModel.Contacts D) {G : SimpleGraph (Fin n)}
    (inc : Incidence G D.low D.high) (v₀ : Fin n) {t u : ℝ} (hu : 0<u) (hut : u≤t) (ht : t≤1/4) :
    ScalarLayout.Layout G (cycle D t) (marked D H) (bridges D H u) v₀ (coeff t u) 2 t u := by
  have bound (v : Fin n) (q : Id D v) := coefficient_bounds (kind (window D q)) (hu.trans_le hut) ht
  refine ⟨inc,fun _ => pred_cycle _,fun _ => pred_injective _,fun v q => pred_ne (by have := row_count D H v; omega) q,
    in_range hu hut ht,fun v q => (bound v q).1,fun v q => (bound v q).2.1,
    fun v q => (bound v q).2.2.1,?_,?_,?_,fun e => ⟨tip_unmarked D H e .lower,tip_unmarked D H e .upper⟩,?_⟩
  · intro v q
    change |wc _ t| ≤ 2*t
    rw [abs_of_nonneg (by linarith only [(bound v q).2.2.2.1,hu,hut])]
    exact (bound v q).2.2.2.2
  · constructor
    · intro e q h
      rcases h with rfl|rfl <;>
        simp only [CycleMarginals.flatten,bridges,cycle,coeff,edge_kind,and_self]
    · intro e; exact ⟨rfl,rfl,rfl⟩
  · intro q e f h k
    rcases h with h|h <;> rcases k with k|k <;> exact uses_one D H h k
  · intro v
    simp only [cycle,mark_kind,and_self]

end MostLikelyDelaunay.Probability
