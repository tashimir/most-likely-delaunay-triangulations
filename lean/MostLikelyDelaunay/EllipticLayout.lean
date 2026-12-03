-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticGeometry

set_option maxHeartbeats 3200000
namespace MostLikelyDelaunay.EllipticLayout
open OrthogonalVisibility RouteGeometry CellRealization Probability EllipticGeometry
open CycleRecords CellTests BlockLaw ConstantDecoding CandidateScales EllipticProjection

variable (M : ℂ ≃L[ℝ] ℂ)

noncomputable def cycleData (D : Bars n m) (t : ℚ) (v : Fin n) : LinearCycle (Id D v) :=
  let coeff (q : Id D v) := vals M (cycleRecord t (window D q))
  ⟨pred,fun q=>(coeff q).1,fun q=>(coeff q).2.1,fun q=>(coeff q).2.2,fun _=>0⟩

noncomputable def bridgeData (D : Bars n m) (H : GridCellContactModel.Contacts D) (u : ℚ) :
    Bridges (Sigma (Id D)) (Fin m) :=
  let coeff (e : Fin m) := vals M (bridgeCell (RouteGeometry.bridge (corridor D e)) u)
  ⟨fun e=>onEdge D H e .lower,fun e=>onEdge D H e .upper,
   fun e=>(coeff e).1,fun e=>(coeff e).2.1,fun e=>(coeff e).2.2⟩

noncomputable def coeffs (t u : ℚ) : Coefficients :=
  let a := vals M (corner t)
  let b := vals M (corner u)
  ⟨a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2⟩

theorem layout (D : Bars n m) (H : GridCellContactModel.Contacts D) {G : SimpleGraph (Fin n)}
    (inc : Incidence G D.low D.high) (v₀ : Fin n) {t u : ℚ} (up : 0<u) (ut : u≤t) (ts : t<1/4) :
    ScalarLayout.Layout G (cycleData M D t) (marked D H) (bridgeData M D H u) v₀
      (coeffs M t u) (6*EllipticRanges.condition M) (t:ℝ) (u:ℝ) := by
  let K := 6*EllipticRanges.condition M
  have kp : 0<K := by have h:=EllipticRanges.one_le M;dsimp [K];linarith
  have tp := up.trans_le ut
  have tr : 0<(t:ℝ) := by exact_mod_cast tp
  have low : 0≤(t:ℝ)/K := div_nonneg tr.le kp.le
  have ca := ranges M (corner t) tp ts
  have ba := ranges M (corner u) up (ut.trans_lt ts)
  have rng (v : Fin n) (q : Id D v) := ranges M (cycleRecord t (window D q)) tp ts
  have eqTip (e : Fin m) (s : Side) :
      vals M (actualCell D t u (.inl (onEdge D H e s))) = vals M (corner t) := by
    obtain ⟨sh,para,frame⟩:=tip_frame D H t u e s
    exact frame_vals M sh para frame
  have eqBridge (e : Fin m) :
      vals M (bridgeCell (RouteGeometry.bridge (corridor D e)) u)=vals M (corner u) :=
    frame_vals M rfl rfl (Or.inl rfl)
  have eqMark (v : Fin n) :
      vals M (actualCell D t u (.inl ⟨v,marked D H v⟩))=vals M (mark t) := by
    obtain ⟨sh,para,frm⟩:=marked_frame D H t u v
    exact frame_vals M sh para (Or.inl frm)
  refine ⟨inc,fun _=>pred_cycle _,fun _=>pred_injective _,fun v q=> pred_ne (by have:=row_count D H v;omega) q,
    ?_,fun v q=>(rng v q).1,fun v q=>(rng v q).2.1,fun v q=>(rng v q).2.2.1,?_,?_,?_,
    fun e=>⟨tip_unmarked D H e .lower,tip_unmarked D H e .upper⟩,?_⟩
  · refine ⟨ca.1,?_,ca.2.2.2.1,ca.2.2.2.2,ba.1,ba.2.1,ba.2.2.1,ba.2.2.2.1,ba.2.2.2.2⟩
    change |(vals M (corner t)).2.1|≤_
    rw [abs_of_nonneg (low.trans ca.2.1)]
    exact ca.2.2.1
  · intro v q
    change |(vals M (cycleRecord t (window D q))).2.2|≤_
    rw [abs_of_nonneg (low.trans (rng v q).2.2.2.1)]
    exact (rng v q).2.2.2.2
  · constructor
    · intro e q hit
      rcases hit with rfl|rfl <;> first
        | exact ⟨congrArg Prod.fst (eqTip e _),congrArg (fun r=>r.2.1) (eqTip e _),congrArg (fun r=>r.2.2) (eqTip e _)⟩
    · intro e
      exact ⟨congrArg Prod.fst (eqBridge e),congrArg (fun r=>r.2.1) (eqBridge e),congrArg (fun r=>r.2.2) (eqBridge e)⟩
  · intro q e f a b
    rcases a with a|a <;> rcases b with b|b <;> exact uses_one D H a b
  · intro v
    have h:=(eqMark v).trans (eqMark v₀).symm
    exact ⟨congrArg Prod.fst h,congrArg (fun r=>r.2.1) h,congrArg (fun r=>r.2.2) h⟩

end MostLikelyDelaunay.EllipticLayout
