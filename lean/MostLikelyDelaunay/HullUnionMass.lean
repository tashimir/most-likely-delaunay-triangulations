-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullUnion
import MostLikelyDelaunay.HullAntiConcentration

namespace MostLikelyDelaunay.HullUnionMass
open MeasureTheory ProbabilityTheory IncirclePolynomial HullGeometry HullSupport
open HullInside HullPolygon HullBands HullUnion HullAntiConcentration

private theorem cap_meas (m i : ℕ) (p o : Point) :
    MeasurableSet {z : Point | o+z∈triangle m i p} := by
  exact (by exact (Set.Finite.isCompact_convexHull ℝ (by simp : ({lower m i,lower m (i+1),p}:Set Point).Finite)).isClosed.measurableSet :
    MeasurableSet (triangle m i p)).preimage (continuous_const.add continuous_id).measurable

private theorem vertical_null (o : Point) (x : ℝ) :
    standardPair {z : Point | (o+z).1=x}=0 := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have eq : {z : Point | (o+z).1=x} = ({x-o.1}:Set ℝ) ×ˢ (Set.univ:Set ℝ) := by
    ext z;change (o.1+z.1=x) ↔ z.1=x-o.1 ∧ True
    constructor
    · intro e;exact ⟨by linarith,trivial⟩
    · rintro ⟨e,_⟩;linarith
  rw [eq];simp [standardPair]

private theorem edge_null (m i : ℕ) (o : Point) :
    standardPair {z : Point | height m i (o+z)=0}=0 := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let X:={z : Point | height m i (o+z)=0}
  have ms : MeasurableSet X := by
    apply isClosed_eq _ continuous_const |>.measurableSet
    unfold height;fun_prop
  unfold standardPair; rw [Measure.prod_apply ms]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards with x
  let y:=HullSupport.slope m i*(o.1+x)-20*i*(i+1:ℝ)-o.2
  have eq : Prod.mk x ⁻¹' X = ({y}:Set ℝ) := by
    ext z;change o.2+z-HullSupport.slope m i*(o.1+x)+20*i*(i+1:ℝ)=0 ↔ z=y
    dsimp [y];constructor <;> intro h <;> linarith
  change (gaussianReal 0 1) (Prod.mk x ⁻¹' X)=0
  rw [eq,measure_singleton]

theorem probe {m : ℕ} (hm:0<m) (o : Point) (X : ℕ→Point)
    (hx:∀ i,i<m → |(X i).1-(middle m i).1|≤1/(m+1:ℝ))
    (hy:∀ i,i<m → |(X i).2-(middle m i).2|≤1) :
    let S:=(Finset.univ : Finset (Fin m)).filter (fun i : Fin m=>height m i (X i)<0)
    standardPair.real {z | o+z∈allSites m X} = standardPair.real {z | o+z∈core m}+
      ∑ i∈S,standardPair.real {z | o+z∈triangle m i (X i)} := by
  classical
  intro S
  let B:={z : Point | o+z∈core m}
  let D (i:Fin m):={z : Point | o+z∈triangle m i (X i)}
  let : IsProbabilityMeasure standardPair := inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  have mem (i:Fin m) : i∈S ↔ height m i (X i)<0 := by simp [S]
  have opened : {z : Point | o+z∈allSites m X}=B ∪ ⋃ i∈S,D i := by
    ext z;rw [Set.mem_ofPred_eq,region hm X hx hy]
    simp only [Set.mem_union,Set.mem_iUnion,mem];rfl
  have split_core (i : Fin m) (act:i∈S) : AEDisjoint standardPair B (D i) := by
    apply measure_mono_null _ (edge_null m i o)
    rintro z ⟨zB,zD⟩
    exact le_antisymm (triangle_side m i (X i) ((mem i).mp act).le zD) (core_inside m i i.isLt zB)
  have band (i:Fin m) {z:Point} (h:z∈D i) := by
    have v:=horizontal_bounds i.isLt _ (hx _ i.isLt) (hy _ i.isLt)
    exact triangle_strip m i _ v.1 v.2.1 h
  have left (i j:Fin m) (ord:i<j) : AEDisjoint standardPair (D i) (D j) := by
    apply measure_mono_null _ (vertical_null o (20*(j.val:ℝ)))
    rintro z ⟨zi,zj⟩
    have h : (i.val:ℝ)+1≤j.val := by exact_mod_cast ord
    exact le_antisymm (by linarith only [(band i zi).2,h]) (band j zj).1
  have dd : (↑S:Set (Fin m)).Pairwise (fun i j=>AEDisjoint standardPair (D i) (D j)) := by
    intro i _ j _ ne
    rcases lt_or_gt_of_ne ne with a|a
    exacts [left i j a,(left j i a).symm]
  have meas (i:Fin m) : MeasurableSet (D i) := cap_meas m i _ o
  have joint : AEDisjoint standardPair B (⋃ i∈S,D i) := by
    simp only [AEDisjoint,Set.inter_iUnion,measure_iUnion_null_iff]
    exact split_core
  rw [opened,measureReal_union₀ ((Finset.measurableSet_biUnion S (fun i _=>meas i)).nullMeasurableSet) joint (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_biUnion_finset₀ dd (fun i _=>(meas i).nullMeasurableSet)]

end MostLikelyDelaunay.HullUnionMass
