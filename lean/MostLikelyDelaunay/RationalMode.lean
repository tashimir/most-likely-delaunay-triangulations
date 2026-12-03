-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.TieWitness
import MostLikelyDelaunay.TypeMaximum
import Mathlib.Topology.Baire.Lemmas

namespace MostLikelyDelaunay.RationalMode
open MeasureTheory LineDensity TieWitness Set Reduction TypeMaximum Filter

theorem realizes_iff {n} (T : Faces n) : Realizes T ↔ Fallback.Valid T := by
  constructor
  · rintro ⟨a,_,_,read⟩
    exact Fallback.valid_observed (sites a) read
  · rintro ⟨p,col,circ,rfl⟩
    let a := Fin.append (fun i=> (p i).1) (fun i=>(p i).2)
    have same : sites a=p := by
      funext i
      change (Fin.append _ _ (Fin.castAdd n i), Fin.append _ _ (Fin.natAdd n i))=p i
      rw [Fin.append_left,Fin.append_right]
    refine ⟨a,same ▸ col,same ▸ circ,?_⟩
    simp only [same,TypeClassifier.geometric,col,circ,and_self,ite_true]

noncomputable def prob {n} (a : Vector (n+n)) (T : Faces n) := (joint a 1).real (event T)

theorem rational_unique {n : ℕ} {U : Set (Vector (n+n))} (uOpen : IsOpen U) (uNonempty : U.Nonempty) :
    ∃ q : Fin (n+n) → ℚ, (fun i => (q i : ℝ)) ∈ U ∧
      Function.Injective (fun T : {T : Faces n // Fallback.Valid T} => prob (fun i=>(q i : ℝ)) T.val) ∧
      ∃ t ∈ types n, ∀ s∈types n, s≠t → prob (fun i=>(q i : ℝ)) s < prob (fun i=>(q i : ℝ)) t := by
  classical
  let I := {p : Faces n × Faces n // Realizes p.1 ∧ Realizes p.2 ∧ p.1≠p.2}
  let good (i : I) := {a : Vector (n+n) | prob a i.val.1 ≠ prob a i.val.2}
  have goodProps (i : I) : IsOpen (good i) ∧ Dense (good i) := by
    obtain ⟨w,h⟩ := separates i.property.1 i.property.2.2
    exact TieContinuity.separated_open_dense (measurable_event _) (measurable_event _) w h
  have op := isOpen_iInter_of_finite (fun i : I=>(goodProps i).1)
  have de := dense_iInter_of_isOpen (fun i : I=>(goodProps i).1) (fun i=>(goodProps i).2)
  obtain ⟨a,ha,hu⟩ := de.exists_mem_open uOpen uNonempty
  have rats : DenseRange (Pi.map fun _ : Fin (n+n) => ((↑) : ℚ→ℝ)) :=
    DenseRange.piMap (fun _=>Rat.denseRange_cast)
  obtain ⟨q,hq⟩ := rats.exists_mem_open (uOpen.inter op) ⟨a,hu,ha⟩
  let x : Vector (n+n) := fun i=>(q i : ℝ)
  have distinct (s t : Faces n) (hs : Fallback.Valid s) (ht : Fallback.Valid t) (ne : s≠t) :
      prob x s≠prob x t :=
    Set.mem_iInter.mp hq.2 (⟨(s,t),(realizes_iff _).2 hs,(realizes_iff _).2 ht,ne⟩ : I)
  refine ⟨q,hq.1,?_,?_⟩
  · intro s t eqn
    apply Subtype.ext
    exact not_not.mp (fun ne=>distinct _ _ s.property t.property ne eqn)
  · obtain ⟨t,ht,win⟩ := (types n).exists_mem_eq_sup' (nonempty_types n) (prob x)
    refine ⟨t,ht,fun s hs ne=>lt_of_le_of_ne ?_ (distinct s t ((mem_types _).1 hs) ((mem_types _).1 ht) ne)⟩
    rw [←win]
    exact Finset.le_sup' (prob x) hs

end MostLikelyDelaunay.RationalMode
