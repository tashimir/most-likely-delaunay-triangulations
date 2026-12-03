-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GeometryObservation

namespace MostLikelyDelaunay.GeometryLinear

open IncirclePolynomial IncircleStability IncircleLinearization LocalCircumdisk CellRealization
open GeometryLabels GeometryArea DecisionPerturbation

def back : Dir → Dir | .east=>.east | .north=>.south | .west=>.west | .south=>.north

private theorem add_rotate (d : Dir) (p q : Point) :
    rotateReal d (p+q)=rotateReal d p+rotateReal d q := by
  cases d <;> ext <;> simp [rotateReal,add_comm]

private theorem inverse (d : Dir) (p : Point) : rotateReal d (rotateReal (back d) p)=p := by
  cases d <;> ext <;> simp [back,rotateReal]

private theorem motion (d : Dir) (σ : ℝ) (v z : Point) :
    rotateReal d (move σ v z) =move σ (rotateReal d v) (rotateReal d z) := by
  cases d <;> ext <;> simp [move,rotateReal,smul_eq_mul,add_comm]

private theorem box (d : Dir) {h : ℝ} {p : Point} (hp : Box h p) : Box h (rotateReal d p) := by
  obtain ⟨hx,hy⟩:=hp
  cases d <;> simp [rotateReal,Box,hx,hy]

private theorem inc_rotate (d : Dir) (a b c z : Point) :
    incircle (rotateReal d a) (rotateReal d b) (rotateReal d c) (rotateReal d z)=incircle a b c z := by
  cases d <;> simp [rotateReal,incircle,orient,normSq] <;> ring

noncomputable def linear (c : Cell) (v : Fin 4→Point) : ℝ :=
  let V (i) := rotateReal (back c.dir) (v i)
  let ray (i) := dot (reference c i) (V i)
  DecisionReadout.value (kind c.shape) c.t (ray 0) (ray 1) (ray 2) (ray 3)

theorem at_cell (c : Cell) (par : 0<c.t ∧ c.t<1/4) (world v z : Fin 4→Point) {σ τ R : ℝ}
    (hσ : 0<σ) (hτ : 0<τ) (hτ1 : τ≤1) (scale : σ*(R+2)^2≤τ/320) (coarse : σ*(R+2)≤1)
    (move_eq : ∀ i,world i=GridCurves.realPoint (site c i)+move σ (v i) (z i))
    (hv : ∀ i,Box (R+1) (v i)) (hz : ∀ i,Box (σ*τ/32) (z i)) (gap : τ < |linear c v|) :
    let I := incircle (world 0) (world 1) (world 2) (world 3)
    I≠0 ∧ (0< -hand c*I ↔ 0<linear c v) := by
  intro I
  let V (i) := rotateReal (back c.dir) (v i)
  let Z (i) := rotateReal (back c.dir) (z i)
  let f (i) := reference c i+move σ (V i) (Z i)
  let o := LatticePacking.centre c.pos
  have wf (i) : world i=rotateReal c.dir (f i)+o := by
    rw [move_eq,show f i=_ from rfl,add_rotate,motion,inverse,inverse,←local_eq]
    change _+_=(_-o+_)+o
    abel
  let E := DecisionReadout.exactTest (kind c.shape) (hand c) c.t (move σ (V 0) (Z 0))
    (move σ (V 1) (Z 1)) (move σ (V 2) (Z 2)) (move σ (V 3) (Z 3))
  have get : E=(-hand c/4)*I := by
    dsimp only [I]
    rw [wf,wf,wf,wf,translated,inc_rotate]
    rfl
  have hp : 0<(c.t:ℝ) := by exact_mod_cast par.1
  have hq : (c.t:ℝ)≤1/4 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    exact_mod_cast (show c.t*4≤1 from (le_div_iff₀ (by norm_num)).mp par.2.le)
  have est := nonlarge_cell (kind c.shape) (hand_cases c) hp hq hσ hτ hτ1 scale coarse
    (box (back c.dir) (hv 0)) (box (back c.dir) (hv 1)) (box (back c.dir) (hv 2)) (box (back c.dir) (hv 3))
    (box (back c.dir) (hz 0)) (box (back c.dir) (hz 1)) (box (back c.dir) (hz 2)) (box (back c.dir) (hz 3))
  change |E/σ-linear c v| < τ ∧ (τ < |linear c v| → (0<E ↔ 0<linear c v)) at est
  constructor
  · intro iz
    have zE : E=0 := by rw [get,iz,mul_zero]
    have impossible:=est.1
    rw [zE,zero_div,zero_sub,abs_neg] at impossible
    exact impossible.not_gt gap
  · rw [←est.2 gap,get]
    constructor <;> intro sign <;> linarith

end MostLikelyDelaunay.GeometryLinear
