-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankLaw
import MostLikelyDelaunay.RankOrbit
import MostLikelyDelaunay.GaussianFourSymmetry

namespace MostLikelyDelaunay.RankTypes
open MeasureTheory ProbabilityTheory Reduction TypeClassifier RankLaw RankOrbit
open GaussianFourSymmetry RankGeometry
open scoped RankOrbit Function

abbrev Arrays (n : ℕ) := LineDensity.Vector n × LineDensity.Vector n
def plane {n : ℕ} (z : Arrays n) (i : Fin n) : Point := (z.1 i,z.2 i)
def event {n : ℕ} (F : Faces n) := {z : Arrays n | classify (plane z)=some F}
noncomputable def prob {n : ℕ} (F : Faces n) := ((law n).prod (law n)).real (event F)

theorem measurable_event {n : ℕ} (F : Faces n) : MeasurableSet (event F) := by
  let : MeasurableSpace (Option (Faces n)) := ⊤
  let : MeasurableSingletonClass (Option (Faces n)) := ⟨fun _=>trivial⟩
  exact (TypeClassifier.measurable.comp (Measurable.of_eval fun i=>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))
    (measurableSet_singleton (some F))

theorem maps {n : ℕ} (g : Labels n) (F : Faces n) : relabel g F=renamed g F := by
  ext f
  simp [relabel,renamed,DecoderFaces.carry,Finset.map_eq_image]

theorem invariant {n : ℕ} (F : Faces n) (g : Labels n) : prob (relabel g F)=prob F :=by
  let e:=MeasurableEquiv.piCongrLeft (fun _ : Fin n=>ℝ) g
  have h:MeasurePreserving e (law n) (law n):=
    measurePreserving_piCongrLeft (α:=fun _ : Fin n=>ℝ) (fun _=>gaussianReal 0 1) g
  have pre : Prod.map e e ⁻¹' event (relabel g F) =event F := by
    ext z
    change classify (plane (Prod.map e e z))=some (relabel g F) ↔ classify (plane z)=some F
    have id : plane (Prod.map e e z)=plane z ∘ g.symm :=by
      funext i
      have get (y : LineDensity.Vector n) : e y i=y (g.symm i) :=by
        simpa using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin n=>ℝ) g y (g.symm i)
      exact Prod.ext (get z.1) (get z.2)
    rw [id,classifier,maps]
    have inj:Function.Injective (renamed g) := Finset.map_injective _
    cases classify (plane z) <;> simp [inj.eq_iff]
  unfold prob
  simp only [measureReal_def,←(h.prod h).measure_preimage (measurable_event (relabel g F)).nullMeasurableSet,pre]

abbrev Orbit {n : ℕ} (F : Faces n) :=MulAction.orbit (Labels n) F

theorem orbit_mass {n : ℕ} (F : Faces n) :
    (Nat.card (Orbit F):ℝ)*prob F=((law n).prod (law n)).real (⋃ t:Orbit F,event t.val) :=by
  classical
  have disj : Pairwise (Disjoint on fun t:Orbit F=>event t.val) :=by
    intro t u ne
    apply Set.disjoint_left.mpr
    intro z a b
    exact ne (Subtype.ext (Option.some.inj (a.symm.trans b)))
  rw [measureReal_iUnion_fintype disj (fun t=>measurable_event t.val)]
  have same (t:Orbit F) : ((law n).prod (law n)).real (event t.val)=prob F :=by
    obtain ⟨g,hg⟩:=t.property
    change relabel g F=t.val at hg
    exact hg ▸ invariant F g
  simp only [same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

theorem probability_times_orbit_le {n : ℕ} (F : Faces n) :
    (Nat.card (Orbit F):ℝ)*prob F≤1 :=by
  rw [orbit_mass]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem convex_probability_times_orbit {n : ℕ} (F : Faces n)
    (convex : ∀ p : Fin n→Point,classify p=some F→ConvexPosition p) :
    (Nat.card (Orbit F):ℝ)*prob F ≤ (16:ℝ)^n/n.factorial := by
  rw [orbit_mass]
  apply (measureReal_mono ?_).trans (convex_rare n)
  intro z hz
  obtain ⟨t,ht⟩:=Set.mem_iUnion.mp hz
  obtain ⟨g,hg⟩:=t.property
  change RankOrbit.relabel g F=t.val at hg
  change classify (plane z)=some t.val at ht
  rw [←hg,maps] at ht
  have pulled:=classifier (plane z) g.symm
  rw [ht] at pulled
  have cancel : renamed g.symm (renamed g F)=F :=by
    rw [←maps,←maps]
    change g⁻¹ • (g • F)=F
    exact inv_smul_smul g F
  rw [Option.map_some,cancel,Equiv.symm_symm] at pulled
  have back:=convex_relabel (convex _ pulled) g.symm
  change ConvexPosition (plane z)
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using back

end MostLikelyDelaunay.RankTypes
