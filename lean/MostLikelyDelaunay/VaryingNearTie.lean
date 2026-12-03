-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.VaryingError
import MostLikelyDelaunay.Strip

namespace MostLikelyDelaunay.VaryingNearTie
open MeasureTheory ProbabilityTheory CellRealization GeometryRays GeometryLabels
open GeometryFields GeometryArea Strip DecisionReadout
open scoped InnerProductSpace ENNReal

noncomputable def stages (c : Cell) (off : Fin 4→ℂ) (a b z d : ℂ) : ℝ :=
  value (kind c.shape) c.t (inner ℝ (ray c 0) (a+off 0)) (inner ℝ (ray c 1) (b+off 1))
    (inner ℝ (ray c 2) (z+off 2)) (inner ℝ (ray c 3) (d+off 3))

noncomputable def score (c : Cell) (off : Fin 4→ℂ) (w : Fin 4→ℂ) :=stages c off (w 0) (w 1) (w 2) (w 3)

theorem geometric (c : Cell) (off w : Fin 4→ℂ) :
    GeometryLinear.linear c (fun i=>vel (w i) (off i))=score c off w :=by
  dsimp only [GeometryLinear.linear,score,stages,vel]
  simp only [with_noise]

theorem ray_unit (c : Cell) (i : Fin 4) : ‖ray c i‖=1 :=by
  have e:=vertices_unit c (x:=site c i) (List.getElem_mem ..)
  change ((site c i).1-(centre c.pos).1)^2+((site c i).2-(centre c.pos).2)^2=1 at e
  have e' : ((site c i).1-(centre c.pos).1:ℝ)^2+
      ((site c i).2-(centre c.pos).2:ℝ)^2=1 :=by exact_mod_cast e
  have norm:=Complex.sq_norm (ray c i)
  change ‖ray c i‖^2=_*_+_*_ at norm
  change ‖ray c i‖^2=((site c i).1-(centre c.pos).1:ℝ)*((site c i).1-(centre c.pos).1:ℝ)+
    ((site c i).2-(centre c.pos).2:ℝ)*((site c i).2-(centre c.pos).2:ℝ) at norm
  nlinarith only [norm,e',norm_nonneg (ray c i)]

private theorem fibre {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]
    {S : Set (A×B)} {k : ℝ≥0∞} (ms : MeasurableSet S) (each : ∀ a,Q (Prod.mk a ⁻¹' S)≤k) :
    (P.prod Q) S≤k :=by
  rw [Measure.prod_apply ms]
  exact (lintegral_mono each).trans_eq (by simp)

set_option maxHeartbeats 1200000 in
theorem local_bound (ν : Measure ℂ) [IsProbabilityMeasure ν] {G τ : ℝ} (hg : 0≤G)
    (hτ : 0≤τ) (strips : BoundedStrips ν G) (c : Cell) (off : Fin 4→ℂ) :
    (Measure.pi (fun _ : Fin 4=>ν)).real {w | |score c off w|≤τ}≤2*G*τ :=by
  let S : Set (ℂ × ℂ × ℂ × ℂ):={p | |stages c off p.1 p.2.1 p.2.2.1 p.2.2.2|≤τ}
  have ms:MeasurableSet S:=by
    apply measurableSet_le _ measurable_const
    unfold stages value
    fun_prop
  have g:=((MeasurePreserving.id ν).prod (measurePreserving_piFinTwo (fun _ : Fin 2=>ν))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3=>ν) 0)
  have f:=((MeasurePreserving.id ν).prod g).comp (measurePreserving_piFinSuccAbove (fun _ : Fin 4=>ν) 0)
  apply (f.measureReal_preimage ms.nullMeasurableSet).le.trans
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mp
  apply fibre _ _ ms
  intro a
  apply fibre _ _ (ms.preimage (measurable_const.prodMk measurable_id))
  intro b
  apply fibre _ _ ((ms.preimage (measurable_const.prodMk measurable_id)).preimage (measurable_const.prodMk measurable_id))
  intro z
  let y := DecisionCell.wa (kind c.shape) c.t*inner ℝ (ray c 0) (a+off 0) -
    DecisionCell.wb c.t*inner ℝ (ray c 1) (b+off 1) +
    DecisionCell.wc (kind c.shape) c.t*inner ℝ (ray c 2) (z+off 2)-inner ℝ (ray c 3) (off 3)
  have loc (d : ℂ) : stages c off a b z d=y-inner ℝ (ray c 3) d :=by
    simp only [stages,value,y,inner_add_right]
    ring
  have interval:Prod.mk z ⁻¹' (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' S))=
      (fun d=>inner ℝ (ray c 3) d) ⁻¹' Set.Icc (y-τ) (y+τ) :=by
    ext d
    change |stages c off a b z d|≤τ ↔ _ ∧ _
    rw [loc,abs_le]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  change ν (Prod.mk z ⁻¹' (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' S)))≤_
  rw [interval]
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
  have bound:=strips (ray c 3) (ray_unit _ _) (y-τ) (y+τ) (by linarith)
  exact bound.trans_eq (by ring)

theorem all_cells {I J : Type*} [Fintype I] [Fintype J] (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {G τ : ℝ} (hg : 0≤G) (hτ : 0≤τ) (strips : BoundedStrips ν G)
    (cell : J→Cell) (labels : J→Fin 4→I) (four : ∀ j,Function.Injective (labels j))
    (off : I→ℂ) :
    (Measure.pi (fun _ : I=>ν)).real {w | ∃ j,|score (cell j) (off ∘ labels j) (w ∘ labels j)|≤τ}
      ≤ 2*G*Fintype.card J*τ :=by
  rw [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le _).trans
  have one (j : J) :
      (Measure.pi (fun _ : I=>ν)).real {w | |score (cell j) (off ∘ labels j) (w ∘ labels j)|≤τ}≤2*G*τ :=by
    let S:={w | |score (cell j) (off ∘ labels j) w|≤τ}
    have ms:MeasurableSet S:=by apply measurableSet_le _ measurable_const;unfold score stages value; fun_prop
    apply ((SharedCoordinates.reindex_iid ν _ (four j)).measureReal_preimage ms.nullMeasurableSet).le.trans
    exact local_bound ν hg hτ strips _ _
  calc _ ≤ ∑ _ : J, 2*G*τ :=Finset.sum_le_sum (fun j _=>one j)
       _ = _ :=by simp;ring

end MostLikelyDelaunay.VaryingNearTie
