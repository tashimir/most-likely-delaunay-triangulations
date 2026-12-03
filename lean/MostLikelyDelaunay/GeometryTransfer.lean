-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GeometryLinear
import MostLikelyDelaunay.GeometryAssembly

namespace MostLikelyDelaunay.GeometryTransfer

open IncirclePolynomial IncircleStability LocalCircumdisk LocalFaces ReadDecoder CellRealization
open GeometryLabels DecisionPerturbation

private theorem moveRadius {σ τ R : ℝ} (hσ : 0<σ) (hτ : τ≤1) {v z : Point}
    (hv : Box (R+1) v) (hz : Box (σ*τ/32) z) : radius (move σ v z)≤2*(σ*(R+2)) := by
  let u := σ*(R+2)
  have each (x y : ℝ) (hx : |x|≤R+1) (hy : |y|≤σ*τ/32) : |σ*x+y|≤u := by
    dsimp [u]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos hσ]
    linarith only [mul_le_mul_of_nonneg_left hx hσ.le,mul_le_mul_of_nonneg_left hτ hσ.le,hy,hσ]
  have L := each _ _ hv.1 hz.1
  have M := each _ _ hv.2 hz.2
  have p : 0≤u := (abs_nonneg _).trans L
  have power := sq_radius (move σ v z)
  change radius (move σ v z)^2=(σ*v.1+z.1)^2+(σ*v.2+z.2)^2 at power
  change _≤2*u
  apply (sq_le_sq₀ (radius_nonneg _) (by positivity : 0≤2*u)).mp
  nlinarith only [sq_le_sq' (abs_le.mp L).1 (abs_le.mp L).2,
    sq_le_sq' (abs_le.mp M).1 (abs_le.mp M).2,power,sq_nonneg u,p]

theorem cell {xs : List GridCurves.Point} {c : Cell} (chart : Chart xs c)
    (par : 0<c.t ∧ c.t<1/4) (world : Label xs→Point) (vel jitter : Fin 4→Point)
    (S : Finset (Label xs)) (mem : ∀ i,chart.vertex i∈S)
    (keep : StabilityFaces.Preserves (fun i : S => GridCurves.realPoint (xs.get i.val))
      (fun i : S => world i.val))
    {σ τ R : ℝ} (hσ : 0<σ) (hτ : 0<τ) (hτ1 : τ≤1) (scale : σ*(R+2)^2≤τ/320)
    (unitBound : 2*(σ*(R+2))≤1/800) (cellBound : 2*(σ*(R+2))≤(c.t:ℝ)/800)
    (move_eq : ∀ i,world (chart.vertex i)=GridCurves.realPoint (site c i)+move σ (vel i) (jitter i))
    (hv : ∀ i,Box (R+1) (vel i)) (hz : ∀ i,Box (σ*τ/32) (jitter i))
    (gap : τ < |GeometryLinear.linear c vel|) :
    let read := cellSign (fun s side => decide (labelledFace chart.vertex (s == false) side ∈ labelledTriangles world Finset.univ))
    (∀ z,read=some z → z=decide (0<GeometryLinear.linear c vel)) ∧
    (read=none → ∃ i∉S,LatticePacking.reaches (world i) c.pos) := by
  let P (i) := world (chart.vertex i)
  have coarse : σ*(R+2)≤1 := by linarith only [unitBound]
  have det := GeometryLinear.at_cell c par P vel jitter hσ hτ hτ1 scale coarse move_eq hv hz gap
  have fine (i) : radius (P i-GridCurves.realPoint (site c i))≤2*(σ*(R+2)) := by
    dsimp [P]; rw [move_eq,add_sub_cancel_left]; exact moveRadius hσ hτ1 (hv i) (hz i)
  have read := GeometryObservation.observe chart par world S mem keep unitBound cellBound fine det.1
  refine ⟨fun z seen => (read.1 z seen).trans ?_,read.2⟩
  exact decide_eq_decide.mpr det.2

def labels (xs : List GridCurves.Point) (c : Cell) : Fin 4→ℕ := fun i => xs.idxOf (site c i)

theorem labels_correct {xs : List GridCurves.Point} {c : Cell} (ch : Chart xs c) (nd : xs.Nodup) (i) :
    labels xs c i=(ch.vertex i).val := by
  rw [labels,←ch.reads]
  exact nd.idxOf_getElem _ (ch.vertex i).isLt

end MostLikelyDelaunay.GeometryTransfer
