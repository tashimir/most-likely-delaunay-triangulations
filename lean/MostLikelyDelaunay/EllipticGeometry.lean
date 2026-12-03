-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticTest
import MostLikelyDelaunay.ProbabilityLayout
import MostLikelyDelaunay.GeometryRays

namespace MostLikelyDelaunay.EllipticGeometry
open CellRealization GeometryArea GeometryRays EllipticProjection
open IncirclePolynomial OrthogonalVisibility Probability RouteGeometry CycleRecords

def toC (p : Point) : ℂ := ⟨p.1,p.2⟩

noncomputable def turnUnit : Dir → ℂ
  | .east => 1
  | .north => Complex.I
  | .west => -1
  | .south => -Complex.I

private theorem unit_turn (dir : Dir) : ‖turnUnit dir‖=1 := by cases dir <;> simp [turnUnit]
private theorem rotated (dir : Dir) (p : Point) : toC (rotateReal dir p)=turnUnit dir*toC p := by
  cases dir <;> apply Complex.ext <;> simp [toC,rotateReal,turnUnit,Complex.mul_re,Complex.mul_im]

theorem ray_eq (c : Cell) (i : Fin 4) : ray c i=turnUnit c.dir*toC (reference c i) := by
  rw [←rotated,←local_eq]
  apply Complex.ext <;> simp [toC,centered,ray,GridCurves.realPoint,LatticePacking.centre,CellRealization.centre]

theorem ray_unit (c : Cell) (i : Fin 4) : ‖ray c i‖=1 := by
  have h := vertices_unit c (List.getElem_mem (l:=vertices c) (n:=i.val) (by simp [vertices,localSites]))
  change ((GeometryLabels.site c i).1-(centre c.pos).1)^2+
    ((GeometryLabels.site c i).2-(centre c.pos).2)^2=1 at h
  have r : ‖ray c i‖^2=1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp only [ray]
    rw [←sq,←sq]
    exact_mod_cast h
  nlinarith only [r,norm_nonneg (ray c i)]

theorem near (c : Cell) (ht : 0≤c.t) : ‖ray c 0-ray c 3‖≤2*(c.t:ℝ) := by
  rw [ray_eq,ray_eq,←mul_sub,norm_mul,unit_turn,one_mul]
  change ‖(1:ℂ)-toC (DecisionCell.fourth (hand c) (c.t:ℝ))‖≤_
  rw [norm_sub_rev]
  exact EllipticRanges.fourth_close _ _ (hand_cases c) (by exact_mod_cast ht)

noncomputable def vals (M : ℂ ≃L[ℝ] ℂ) (c : Cell) : ℝ × ℝ × ℝ :=
  let s (i : Fin 4) := scale M.toContinuousLinearMap (ray c i)
  (DecisionCell.wa (GeometryArea.kind c.shape) c.t*(s 0/s 3),
   DecisionCell.wb c.t*(s 1/s 3),DecisionCell.wc (GeometryArea.kind c.shape) c.t*(s 2/s 3))

theorem ranges (M : ℂ ≃L[ℝ] ℂ) (c : Cell) (ht : 0<c.t) (small : c.t<1/4) :
    let K := EllipticRanges.condition M
    |(vals M c).1-1|≤6*K*c.t ∧ (c.t:ℝ)/(6*K)≤(vals M c).2.1 ∧ (vals M c).2.1≤6*K*c.t ∧
      (c.t:ℝ)/(6*K)≤(vals M c).2.2 ∧ (vals M c).2.2≤6*K*c.t :=
  EllipticRanges.coefficients M _ (by exact_mod_cast ht)
    (by simpa using (Rat.cast_le (K:=ℝ)).mpr small.le) (ray_unit c 0) (ray_unit c 1)
    (ray_unit c 2) (ray_unit c 3) (near c ht.le)

private theorem same_rays {c d : Cell} (sh : c.shape=d.shape) (parameter : c.t=d.t)
    (frame : turnUnit c.dir=turnUnit d.dir ∨ turnUnit c.dir= -turnUnit d.dir) (i : Fin 4) :
    ray c i=ray d i ∨ ray c i= -ray d i := by
  have ref : reference c i=reference d i := by simp [reference,sh,hand,parameter]
  rw [ray_eq,ray_eq,ref]
  rcases frame with eqn|eqn
  · left;rw [eqn]
  · right;rw [eqn,neg_mul]

theorem frame_scale (M : ℂ ≃L[ℝ] ℂ) {c d : Cell} (sh : c.shape=d.shape) (parameter : c.t=d.t)
    (frame : turnUnit c.dir=turnUnit d.dir ∨ turnUnit c.dir= -turnUnit d.dir) (i : Fin 4) :
    scale M.toContinuousLinearMap (ray c i)=scale M.toContinuousLinearMap (ray d i) := by
  rcases same_rays sh parameter frame i with eqn|eqn
  · rw [eqn]
  · rw [eqn,scale_neg]

theorem frame_vals (M : ℂ ≃L[ℝ] ℂ) {c d : Cell} (sh : c.shape=d.shape) (parameter : c.t=d.t)
    (frame : turnUnit c.dir=turnUnit d.dir ∨ turnUnit c.dir= -turnUnit d.dir) : vals M c=vals M d := by
  unfold vals
  simp only [sh,parameter,frame_scale M sh parameter frame]

def corner (t : ℚ) : Cell := ⟨(0,0),.west,.cornerDown,t⟩
def mark (t : ℚ) : Cell := ⟨(0,0),.west,.straightDown,t⟩

theorem tip_frame (D : Bars n m) (H : GridCellContactModel.Contacts D) (t u : ℚ) (e : Fin m) (s : Side) :
    let c:=actualCell D t u (.inl (onEdge D H e s))
    c.shape=(corner t).shape ∧ c.t=t ∧
      (turnUnit c.dir=turnUnit (corner t).dir ∨ turnUnit c.dir= -turnUnit (corner t).dir) := by
  dsimp only [actualCell,onEdge]
  rw [recover]
  cases s <;> simp [cycleRecord,cycleCell,corner,tipRow,tip,CycleRecords.direction,opposite,turn,turnUnit]

theorem marked_frame (D : Bars n m) (H : GridCellContactModel.Contacts D) (t u : ℚ) (v : Fin n) :
    let c:=actualCell D t u (.inl ⟨v,marked D H v⟩)
    c.shape=(mark t).shape ∧ c.t=t ∧ turnUnit c.dir=turnUnit (mark t).dir := by
  dsimp only [actualCell,marked]
  rw [recover]
  simp [cycleRecord,cycleCell,mark,designatedRow,CycleRecords.direction,opposite,turn,turnUnit]

end MostLikelyDelaunay.EllipticGeometry
