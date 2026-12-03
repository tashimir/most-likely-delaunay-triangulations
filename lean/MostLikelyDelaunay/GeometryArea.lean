-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GeometryLabels
import MostLikelyDelaunay.DecisionPerturbation

set_option maxHeartbeats 4500000
set_option maxRecDepth 2500

namespace MostLikelyDelaunay.GeometryArea
open CellRealization GeometryLabels IncirclePolynomial LocalCircumdisk

def kind : CellRealization.Shape → DecisionCell.Shape
  | .cornerUp | .cornerDown => .corner
  | .straightUp | .straightDown => .straight

noncomputable def hand (c : Cell) : ℝ := CellRealization.sign c.shape

theorem hand_cases (c : Cell) : hand c=1 ∨ hand c= -1 := by
  cases h : c.shape <;> norm_num [hand,h,CellRealization.sign]

noncomputable def centered (c : Cell) (i : Fin 4) :=
  GridCurves.realPoint (site c i)-LatticePacking.centre c.pos

def tri : Fin 4 → (Fin 4 × Fin 4 × Fin 4) := ![(0,1,2),(0,2,3),(0,1,3),(1,2,3)]

noncomputable def area (p : Fin 4 → Point) (i : Fin 4) :=
  orient (p (tri i).1) (p (tri i).2.1) (p (tri i).2.2)

noncomputable def rotateReal : Dir → Point → Point
  | .east,p => p
  | .north,p => (-p.2,p.1)
  | .west,p => (-p.1,-p.2)
  | .south,p => (p.2,-p.1)

theorem rotation (d : Dir) (a b c : Point) :
    orient (rotateReal d a) (rotateReal d b) (rotateReal d c) = orient a b c := by
  cases d <;> dsimp only [rotateReal,orient] <;> ring

noncomputable def reference (c : Cell) : Fin 4 → Point := ![DecisionCell.east,
  DecisionCell.entry (kind c.shape) (hand c), DecisionCell.side (hand c), DecisionCell.fourth (hand c) c.t]

theorem local_eq (c : Cell) (i : Fin 4) : centered c i=rotateReal c.dir (reference c i) := by
  fin_cases i <;> cases hh : c.shape <;> cases hd : c.dir <;>
    simp [centered,site,vertices,localSites,place,centre,shift,rotate,entry,side,unit,fourth,CellRealization.sign,
      GridCurves.realPoint,LatticePacking.centre,reference,kind,hand,hh,hd,rotateReal,DecisionCell.east,
      DecisionCell.entry,DecisionCell.side,DecisionCell.fourth]

theorem local_unit (c : Cell) (i : Fin 4) : radius (centered c i)=1 := by
  have h : VoronoiSegment.sq (site c i) (centre c.pos)=1 := vertices_unit c (List.getElem_mem ..)
  have cast : normSq (centered c i)=1 := by
    unfold centered normSq
    dsimp only [Prod.fst_sub,Prod.snd_sub,GridCurves.realPoint,LatticePacking.centre]
    unfold VoronoiSegment.sq centre at h
    exact_mod_cast h
  simp [radius,cast]

theorem base_area (c : Cell) (par : 0<c.t ∧ c.t<1/4) (i : Fin 4) :
    (c.t:ℝ)≤ -hand c * area (centered c) i := by
  have p : 0<(c.t:ℝ) := by exact_mod_cast par.1
  have q : (c.t:ℝ)≤1/4 := by
    have h : c.t * 4 ≤ 1 := (le_div_iff₀ (by norm_num)).mp par.2.le
    apply (le_div_iff₀ (by norm_num)).mpr
    exact_mod_cast h
  obtain ⟨abc,bcd,acd,abd⟩:= DecisionCell.cofactors (kind c.shape) (hand_cases c) (c.t:ℝ)
  obtain ⟨wa,wb,_,wc,_⟩:=DecisionCell.coefficient_bounds (kind c.shape) p q
  have a:= (abs_le.mp wa).1
  dsimp only [area]
  simp only [local_eq,rotation]
  fin_cases i <;> change _≤_ * orient _ _ _ <;> dsimp [tri,reference] <;>
    first | rw [abc]; rcases hand_cases c with h|h <;> rw [h] <;> linarith
          | nlinarith only [bcd,a,q]
          | nlinarith only [acd,wb]
          | nlinarith only [abd,wc]

end MostLikelyDelaunay.GeometryArea
