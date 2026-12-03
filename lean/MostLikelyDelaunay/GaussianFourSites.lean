-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.GaussianFourGeometry
import MostLikelyDelaunay.GaussianFourCoordinates
import MostLikelyDelaunay.GaussianFourSymmetry

open MeasureTheory
namespace MostLikelyDelaunay.GaussianFourSites
open Reduction TypeClassifier GaussianFourGeometry GaussianFourCoordinates
open GaussianFourSymmetry GaussianFourEvent GaussianShift GaussianFour
open StabilityFaces StabilityGeneric IncirclePolynomial

noncomputable section
abbrev Labels := Finset (Fin 4)
abbrev probability (S : Labels) := (base 8).real (event (encode S))

private theorem orbit2 (S : Labels) (h : S.card=2) :
    ∃ e : Equiv.Perm (Fin 4), renamed e (encode {0,1})=encode S := by
  have all : ∀ U : Labels,U.card=2 → U={0,1} ∨ U={0,2} ∨ U={0,3} ∨ U={1,2} ∨ U={1,3} ∨ U={2,3} := by decide +kernel
  rcases all S h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(Equiv.refl (Fin 4)),by decide +kernel⟩
  · exact ⟨(Equiv.swap (1 : Fin 4) 2),by decide +kernel⟩
  · exact ⟨(Equiv.swap (1 : Fin 4) 3),by decide +kernel⟩
  · exact ⟨(Equiv.swap (0 : Fin 4) 2),by decide +kernel⟩
  · exact ⟨(Equiv.swap (0 : Fin 4) 3),by decide +kernel⟩
  · exact ⟨(Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3),by decide +kernel⟩

private theorem orbit3 (S : Labels) (h : S.card=3) :
    ∃ e : Equiv.Perm (Fin 4), renamed e (encode {0,1,2})=encode S := by
  have all : ∀ U : Labels,U.card=3 → U={0,1,2} ∨ U={0,1,3} ∨ U={0,2,3} ∨ U={1,2,3} := by decide +kernel
  rcases all S h with rfl|rfl|rfl|rfl
  · exact ⟨(Equiv.refl (Fin 4)),by decide +kernel⟩
  · exact ⟨(Equiv.swap (2 : Fin 4) 3),by decide +kernel⟩
  · exact ⟨(Equiv.swap (1 : Fin 4) 3),by decide +kernel⟩
  · exact ⟨(Equiv.swap (0 : Fin 4) 3),by decide +kernel⟩

private def q := probability {0,1}
private def r := probability {0,1,2}

private theorem orbit_probability (S : Labels) (h : S.card=2 ∨ S.card=3) :
    probability S = if S.card=2 then q else r := by
  rcases h with two|three
  · obtain ⟨e,eqn⟩ := orbit2 S two
    rw [two];simp only [ite_true]
    simpa only [eqn,probability,q] using exchangeable (encode {0,1}) e
  · obtain ⟨e,eqn⟩ := orbit3 S three
    rw [three];norm_num
    simpa only [eqn,probability,r] using exchangeable (encode {0,1,2}) e

def types := Finset.univ.filter (fun S : Labels => S.card=2 ∨ S.card=3)
private def flank := types.filter (fun S => (2 : Fin 4)∈S ↔ (3 : Fin 4)∉S)

private theorem event_meas (S : Labels) : MeasurableSet (event (encode S)) := by
  let : MeasurableSpace (Option (Faces 4)) := ⊤
  let : MeasurableSingletonClass (Option (Faces 4)) := ⟨fun _ => trivial⟩
  exact (TypeClassifier.measurable.comp (Measurable.of_eval fun _ =>
    (measurable_pi_apply _).prodMk (measurable_pi_apply _))) (measurableSet_singleton _)

private theorem fiber_sum (U : Finset Labels) (P : Set (Fin 8→ℝ))
    (good : ∀ᵐ x ∂base 8, x∈P ↔ mask (raw x)∈U) :
    (base 8).real P = ∑ S∈U,probability S := by
  have eqn : P =ᵐ[base 8] ⋃ S ∈ U,event (encode S) := by
    filter_upwards [good, generic] with x hg g
    apply propext
    change x∈P ↔ x∈⋃ S ∈ U,event (encode S)
    rw [hg]
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨_,hx,chosen g.1 g.2⟩
    · rintro ⟨S,hS,h⟩
      change classify (raw x)=some (encode S) at h
      rw [chosen g.1 g.2] at h
      exact encode_injective (Option.some.inj h) ▸ hS
  rw [measureReal_congr eqn]
  apply measureReal_biUnion_finset _ (fun S _ => event_meas S)
  intro A _ B _ ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact ne (encode_injective (Option.some.inj (hx.symm.trans hy)))

private theorem counts (U : Finset Labels) (h : U ⊆ types) :
    (∑ S∈U,probability S) =
      ((U.filter fun S => S.card=2).card:ℝ)*q + ((U.filter fun S => S.card≠2).card:ℝ)*r := by
  calc _ = ∑ S∈U, if S.card=2 then q else r := Finset.sum_congr rfl (fun S hS =>
      orbit_probability S (Finset.mem_filter.mp (h hS)).2)
    _ = _ := by simp only [Finset.sum_ite,Finset.sum_const,nsmul_eq_mul]

private theorem equations : 6*q+4*r=1 ∧ 4*q+2*r=1/2+Real.arcsin (1/3)/Real.pi := by
  have norm := fiber_sum types Set.univ (by
    filter_upwards [generic] with x g
    simp [types,size g.2])
  have edge := fiber_sum flank {x | 0 < area (raw x) 0 1 2 * area (raw x) 0 1 3} (by
    filter_upwards [generic] with x g
    simp only [flank,types,Finset.mem_filter,Finset.mem_univ,true_and,
      size g.2,true_and,supporting_iff g.1 g.2])
  rw [show (base 8).real Set.univ=1 by simp,counts types (fun _ h => h),
    show (types.filter fun S => S.card=2).card=6 by decide +kernel,
    show (types.filter fun S => S.card≠2).card=4 by decide +kernel] at norm
  rw [GaussianFourCoordinates.supporting,counts flank (Finset.filter_subset _ _),
    show (flank.filter fun S => S.card=2).card=4 by decide +kernel,
    show (flank.filter fun S => S.card≠2).card=2 by decide +kernel] at edge
  exact ⟨by exact_mod_cast norm.symm,by exact_mod_cast edge.symm⟩

theorem coincident (S : Labels) (h : S.card=2 ∨ S.card=3) :
    probability S = if S.card=2 then Real.arcsin (1/3)/Real.pi
      else 1/4-3/2*(Real.arcsin (1/3)/Real.pi) := by
  rw [orbit_probability S h]
  obtain ⟨hn,he⟩ := equations
  split <;> linarith only [hn,he]

theorem bounds (S : Labels) (h : S.card=2 ∨ S.card=3) :
    let p := (base 8).real (actualEvent (encode S))
    if S.card=2 then 0.1039≤p ∧ p≤0.1124 else 0.0835≤p ∧ p≤0.0920 := by
  have exactp := coincident S h
  by_cases two : S.card=2
  · simpa [two] using intervals_from_coincident (encode S) true (by simpa [two] using exactp)
  · simpa [two] using intervals_from_coincident (encode S) false (by simpa [two] using exactp)

theorem four_site_centre_type :
    classify (fun i => GridCurves.realPoint (centres i))=some centreFaces ∧
    ∃ U : Finset (Faces 4),U.card=6 ∧ ∀ F∈U,
      (base 8).real (actualEvent centreFaces)<(base 8).real (actualEvent F) := by
  let U := Finset.univ.filter (fun S : Labels => S.card=2)
  have card : U.card=6 := by decide +kernel
  refine ⟨centre_type,U.image encode,((Finset.card_image_of_injective _ encode_injective).trans card),?_⟩
  intro F h
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp h
  have two := (Finset.mem_filter.mp hS).2
  have ceil := bounds ({0,1,2}:Labels) (Or.inr (by decide))
  have floor := bounds S (Or.inl two)
  have identifying : encode ({0,1,2}:Labels)=centreFaces := by decide +kernel
  simp [two] at floor
  norm_num [identifying] at ceil
  linarith only [floor.1,ceil.2]

end
end MostLikelyDelaunay.GaussianFourSites
