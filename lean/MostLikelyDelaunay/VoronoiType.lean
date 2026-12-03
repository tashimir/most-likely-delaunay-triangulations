-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.Reduction
import MostLikelyDelaunay.StabilityCocircular
import MostLikelyDelaunay.Qualifies

namespace MostLikelyDelaunay.VoronoiType
open MeasureTheory

structure Diagram (α : Type*) where
  vertices : Finset (Finset α)
  edges : Finset (Finset α × Finset α)
  rays : Finset (Finset α)

variable {α : Type*} [DecidableEq α]

def dual (T : Finset (Finset α)) : Diagram α where
  vertices := T
  edges := (T ×ˢ T).filter (fun p => (p.1 ∩ p.2).card=2)
  rays := (T.biUnion (fun t => t.powersetCard 2)).filter (fun e => (T.filter (fun t => e ⊆ t)).card=1)

def primal (V : Diagram α) : Finset (Finset α) := V.vertices

theorem primal_dual (T : Finset (Finset α)) : primal (dual T)=T := rfl

theorem dual_injective : Function.Injective (dual (α:=α)) := fun _ _ h => congrArg primal h

theorem dual_primal {V : Diagram α} (h : V ∈ Set.range (dual (α:=α))) : dual (primal V)=V := by
  obtain ⟨T,rfl⟩:=h
  rfl

theorem mem_range_iff (V : Diagram α) : V ∈ Set.range (dual (α:=α)) ↔ dual (primal V)=V :=
  ⟨dual_primal,fun h => ⟨_,h⟩⟩

theorem mem_edges {T : Finset (Finset α)} {s t : Finset α} :
    (s,t) ∈ (dual T).edges ↔ s ∈ T ∧ t ∈ T ∧ (s ∩ t).card=2 := by
  simp only [dual,Finset.mem_filter,Finset.mem_product,and_assoc]

theorem mem_rays {T : Finset (Finset α)} {e : Finset α} :
    e ∈ (dual T).rays ↔ e.card=2 ∧ (T.filter (fun t => e ⊆ t)).card=1 := by
  simp only [dual,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨t,_,_,h2⟩,h1⟩
    exact ⟨h2,h1⟩
  · rintro ⟨h2,h1⟩
    obtain ⟨t,ht⟩:=Finset.card_eq_one.mp h1
    have mem : t ∈ T.filter (fun t => e ⊆ t) := by
      rw [ht]
      exact Finset.mem_singleton_self t
    rw [Finset.mem_filter] at mem
    exact ⟨⟨t,mem.1,mem.2,h2⟩,h1⟩

section Probability
variable {Ω : Type*}

theorem preimage_dual (f : Ω → Finset (Finset α)) (T : Finset (Finset α)) :
    (fun x => dual (f x)) ⁻¹' {dual T}=f ⁻¹' {T} := by
  ext x
  simp only [Set.mem_preimage,Set.mem_singleton_iff,dual_injective.eq_iff]

theorem preimage_off (f : Ω → Finset (Finset α)) {V : Diagram α} (h : V ∉ Set.range (dual (α:=α))) :
    (fun x => dual (f x)) ⁻¹' {V}=∅ := by
  ext x
  simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
  exact fun e => h ⟨_,e⟩

variable [MeasurableSpace Ω]

theorem qualified_dual_iff (ρ : Measure Ω) (c : ℝ) (f : Ω → Finset (Finset α)) (T : Finset (Finset α)) :
    ProbMode.Qualified ρ c (fun x => dual (f x)) (dual T) ↔ ProbMode.Qualified ρ c f T := by
  unfold ProbMode.Qualified
  rw [preimage_dual]
  constructor
  · intro h u
    simpa only [preimage_dual] using h (dual u)
  · intro h V
    by_cases hV : V ∈ Set.range (dual (α:=α))
    · obtain ⟨u,rfl⟩:=hV
      rw [preimage_dual]
      exact h u
    · rw [preimage_off f hV,measureReal_empty,mul_zero]
      exact measureReal_nonneg

theorem mode_dual_iff (ρ : Measure Ω) (f : Ω → Finset (Finset α)) (T : Finset (Finset α)) :
    UnitScale.IsMode ρ (fun x => dual (f x)) (dual T) ↔ UnitScale.IsMode ρ f T := by
  have h := qualified_dual_iff ρ 1 f T
  simp only [ProbMode.Qualified,one_mul] at h
  exact h

end Probability

noncomputable def observed {n : ℕ} (y : Fin n → GridCurves.Point) (x : Fin n → ℂ) : Diagram (Fin n) :=
  dual (Reduction.observed y x)

noncomputable def probability (ν : Measure ℂ) {n : ℕ} (y : Fin n → GridCurves.Point) (V : Diagram (Fin n)) : ℝ :=
  (Measure.pi (fun _ : Fin n => ν)).real (observed y ⁻¹' {V})

theorem probability_dual (ν : Measure ℂ) {n : ℕ} (y : Fin n → GridCurves.Point) (T : Reduction.Faces n) :
    probability ν y (dual T)=(Measure.pi (fun _ : Fin n => ν)).real (Reduction.observed y ⁻¹' {T}) := by
  unfold probability observed
  rw [preimage_dual]

theorem probability_off (ν : Measure ℂ) {n : ℕ} (y : Fin n → GridCurves.Point) {V : Diagram (Fin n)}
    (h : V ∉ Set.range (dual (α:=Fin n))) : probability ν y V=0 := by
  unfold probability observed
  rw [preimage_off _ h,measureReal_empty]

theorem qualifies_iff (ν : Measure ℂ) {n : ℕ} (y : Fin n → GridCurves.Point) (c : ℝ) (T : Reduction.Faces n) :
    ProbMode.Qualified (Measure.pi (fun _ : Fin n => ν)) c (observed y) (dual T) ↔
      Relative.qualifies ν y c T :=
  qualified_dual_iff _ c _ T

theorem modal_iff (ν : Measure ℂ) {n : ℕ} (y : Fin n → GridCurves.Point) (T : Reduction.Faces n) :
    UnitScale.IsMode (Measure.pi (fun _ : Fin n => ν)) (observed y) (dual T) ↔ Reduction.Modal ν y T :=
  mode_dual_iff _ _ T

theorem card_three (ν : Measure ℂ) [IsProbabilityMeasure ν] {n : ℕ} {y : Fin n → GridCurves.Point}
    {c : ℝ} (hc : 0<c) {T : Reduction.Faces n} (q : Relative.qualifies ν y c T) :
    ∀ t ∈ T, t.card=3 := by
  classical
  let ρ:=Measure.pi (fun _ : Fin n => ν)
  have pos : 0<ρ.real (Reduction.observed y ⁻¹' {T}) := by
    by_contra hle
    rw [not_lt] at hle
    have zero : ∀ u, ρ (Reduction.observed y ⁻¹' {u})=0 := by
      intro u
      have h1 := q u
      have h0 : (0:ℝ)≤ρ.real (Reduction.observed y ⁻¹' {u}) := measureReal_nonneg
      have h2 : ρ.real (Reduction.observed y ⁻¹' {u})≤0 := by
        by_contra hpos
        rw [not_le] at hpos
        have := mul_pos hc hpos
        change c*ρ.real _≤ρ.real _ at h1
        linarith
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm h2 h0)
    have cover : (Set.univ : Set (Fin n → ℂ))=⋃ u, Reduction.observed y ⁻¹' {u} := by
      ext x
      simp
    have null : ρ Set.univ=0 := by
      rw [cover]
      exact measure_iUnion_null zero
    simp [ρ] at null
  obtain ⟨x,hx⟩ : (Reduction.observed y ⁻¹' {T}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h,measureReal_empty] at pos
    exact lt_irrefl _ pos
  intro t ht
  rw [Set.mem_preimage,Set.mem_singleton_iff] at hx
  rw [←hx] at ht
  unfold Reduction.observed LocalFaces.labelledTriangles at ht
  exact (Finset.mem_filter.mp ht).2.1

section Geometry
open IncirclePolynomial LocalCircumdisk

noncomputable def nearest {n : ℕ} (p : Fin n → Point) (z : Point) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, sqdist (p i) z≤sqdist (p j) z)

def GeometricVertex {n : ℕ} (p : Fin n → Point) (F : Finset (Fin n)) : Prop :=
  3≤F.card ∧ ∃ z, nearest p z=F

def GeometricEdge {n : ℕ} (p : Fin n → Point) (s t : Finset (Fin n)) : Prop :=
  GeometricVertex p s ∧ GeometricVertex p t ∧ (s ∩ t).card=2 ∧ ∃ zs zt : Point,
    nearest p zs=s ∧ nearest p zt=t ∧ ∀ l : ℝ, 0<l → l<1 → nearest p (zs+l • (zt-zs))=s ∩ t

def GeometricRay {n : ℕ} (p : Fin n → Point) (e : Finset (Fin n)) : Prop :=
  e.card=2 ∧ ∃ z d : Point, d≠0 ∧ ∀ l : ℝ, 0<l → nearest p (z+l • d)=e

def VoronoiDuality : Prop :=
  ∀ (n : ℕ) (p : Fin n → Point), 3≤n → Function.Injective p → StabilityFaces.NoCollinear p →
    StabilityGeneric.NoCocircular p →
    let V:=dual (LocalFaces.labelledTriangles p Finset.univ)
    (∀ F, F ∈ V.vertices ↔ GeometricVertex p F) ∧ (∀ s t, (s,t) ∈ V.edges ↔ GeometricEdge p s t) ∧
      ∀ e, e ∈ V.rays ↔ GeometricRay p e

theorem observed_geometric (duality : VoronoiDuality) {n : ℕ} (hn : 3≤n) (y : Fin n → GridCurves.Point)
    (x : Fin n → ℂ) :
    let p : Fin n → Point:=fun i => (((y i).1:ℝ)+(x i).re,((y i).2:ℝ)+(x i).im)
    Function.Injective p → StabilityFaces.NoCollinear p → StabilityGeneric.NoCocircular p →
    (∀ F, F ∈ (observed y x).vertices ↔ GeometricVertex p F) ∧
      (∀ s t, (s,t) ∈ (observed y x).edges ↔ GeometricEdge p s t) ∧
      ∀ e, e ∈ (observed y x).rays ↔ GeometricRay p e :=
  fun inj col coc => duality n _ hn inj col coc

end Geometry

end MostLikelyDelaunay.VoronoiType
