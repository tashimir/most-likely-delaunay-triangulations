-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.SearchRadial
import MostLikelyDelaunay.PlanarGaussian

namespace MostLikelyDelaunay.SearchGaussian
open MeasureTheory SingleSchedule SearchCore
open Recovery (PhysicalSearch CanonicalTime)
open Relative (fraction)

theorem constant_factor {c : ℝ} (hc : 0<c) (lc : c≤1) :
    ∃ (F : Constants) (k : ℕ),PhysicalSearch PlanarGaussian.law (fun _=>c) F k ∧
      CanonicalTime PlanarGaussian.law (fun _=>c) F k ∧ GenericQuery F k :=
  SearchRadial.constant_factor PlanarGaussian.law PlanarGaussian.measurable_density
    PlanarGaussian.density_nonneg PlanarGaussian.density_bound PlanarGaussian.radial
    PlanarGaussian.law_eq_withDensity PlanarGaussian.tail hc lc

theorem exact_mode :
    ∃ (F : Constants) (k : ℕ),PhysicalSearch PlanarGaussian.law (fun _=>1) F k ∧
      CanonicalTime PlanarGaussian.law (fun _=>1) F k ∧ GenericQuery F k :=
  constant_factor one_pos le_rfl

theorem exact_mode_modal :
    ∃ (F : Constants) (k : ℕ),ModalSearch PlanarGaussian.law F k ∧
      ModalTime PlanarGaussian.law F k ∧ GenericQuery F k := by
  obtain ⟨F,k,s,t,g⟩:=exact_mode
  exact ⟨F,k,modal_search.1 s,modal_time.1 t,g⟩

theorem decaying_factor {ε : ℝ} (hε : 0<ε) (lε : ε<1) :
    ∃ (F : Constants) (k : ℕ),PhysicalSearch PlanarGaussian.law (fraction ε) F k ∧
      CanonicalTime PlanarGaussian.law (fraction ε) F k ∧ GenericQuery F k :=
  SearchRadial.decaying_factor PlanarGaussian.law PlanarGaussian.measurable_density
    PlanarGaussian.density_nonneg PlanarGaussian.density_bound PlanarGaussian.radial
    PlanarGaussian.law_eq_withDensity PlanarGaussian.tail hε lε

end MostLikelyDelaunay.SearchGaussian
