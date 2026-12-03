-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.GaussianFourEvent
import MostLikelyDelaunay.DecoderFaces

namespace MostLikelyDelaunay.GaussianFourSymmetry
open MeasureTheory ProbabilityTheory Reduction DecoderFaces TypeClassifier
open StabilityFaces StabilityGeneric LineDensity GaussianShift GaussianFourEvent

noncomputable section

def renamed {n} (π : Equiv.Perm (Fin n)) (T : Faces n) : Faces n := T.map (carry π.toEmbedding)

private theorem triangles {n} (p : Sites (Fin n)) (π : Equiv.Perm (Fin n)) :
    LocalFaces.labelledTriangles (p ∘ π.symm) Finset.univ = renamed π (LocalFaces.labelledTriangles p Finset.univ) := by
  classical
  have criterion {F : Finset (Fin n)} :
      F.map π.toEmbedding ∈ LocalFaces.labelledTriangles (p ∘ π.symm) Finset.univ ↔
        F ∈ LocalFaces.labelledTriangles p Finset.univ := by
    simp only [LocalFaces.labelledTriangles,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,
      true_and,Finset.card_map,Finset.forall_mem_map,Finset.mem_univ,forall_true_left,
      Function.comp_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    exact and_congr_right fun _ => exists_congr fun z => exists_congr fun R =>
      and_congr_right fun _ => ⟨fun h j => by simpa using h (π j),fun h j => h (π.symm j)⟩
  ext F
  obtain ⟨G,rfl⟩ : ∃ G : Finset (Fin n), G.map π.toEmbedding = F :=
    ⟨F.map π.symm.toEmbedding,by ext; simp⟩
  rw [criterion]
  exact (Finset.mem_map' (carry π.toEmbedding)).symm

private theorem generic {n} (p : Sites (Fin n)) (π : Equiv.Perm (Fin n)) :
    (NoCollinear (p ∘ π.symm) ∧ NoCocircular (p ∘ π.symm)) ↔ NoCollinear p ∧ NoCocircular p := by
  have go (q : Sites (Fin n)) (e : Equiv.Perm (Fin n)) (good : NoCollinear q ∧ NoCocircular q) :
      NoCollinear (q ∘ e) ∧ NoCocircular (q ∘ e) :=
    ⟨fun a b c ab ac bc => good.1 _ _ _ (e.injective.ne ab) (e.injective.ne ac) (e.injective.ne bc),
     fun a b c j ab ac aj bc bj cj => good.2 _ _ _ _ (e.injective.ne ab) (e.injective.ne ac)
       (e.injective.ne aj) (e.injective.ne bc) (e.injective.ne bj) (e.injective.ne cj)⟩
  refine ⟨fun h => ?_,go p π.symm⟩
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using go _ π h

theorem classifier {n} (p : Sites (Fin n)) (π : Equiv.Perm (Fin n)) :
    classify (p ∘ π.symm) = (classify p).map (renamed π) := by
  classical
  simp only [geometric,generic,triangles]
  split <;> simp_all

private abbrev coordinate : Fin 4 × Fin 2 ≃ Fin 8 := finProdFinEquiv
private def reorder (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 8) :=
  (coordinate.symm.trans (Equiv.prodCongr π (Equiv.refl _))).trans coordinate

private theorem raw_reorder (π : Equiv.Perm (Fin 4)) (x : Vector 8) :
    raw (MeasurableEquiv.piCongrLeft (fun _ : Fin 8 => ℝ) (reorder π) x) = raw x ∘ π.symm := by
  have idx (i : Fin 4) (j : Fin 2) : reorder π (coordinate (i,j)) = coordinate (π i,j) := by simp [reorder]
  have get (i : Fin 4) (j : Fin 2) : MeasurableEquiv.piCongrLeft (fun _ : Fin 8 => ℝ) (reorder π) x
      (coordinate (i,j)) = x (coordinate (π.symm i,j)) := by
    convert MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 8 => ℝ) (reorder π) x (coordinate (π.symm i,j)) using 1
    rw [idx,Equiv.apply_symm_apply]
  have left (i : Fin 4) : (⟨2*i.val,by omega⟩ : Fin 8) = coordinate (i,0) := by apply Fin.ext; simp [coordinate,finProdFinEquiv]
  have right (i : Fin 4) : (⟨2*i.val+1,by omega⟩ : Fin 8) = coordinate (i,1) := by apply Fin.ext; simp [coordinate,finProdFinEquiv,Nat.add_comm]
  funext i
  apply Prod.ext <;> simp only [raw,Function.comp_apply,left,right,get]

theorem exchangeable (T : Faces 4) (π : Equiv.Perm (Fin 4)) :
    (base 8).real (event (renamed π T)) = (base 8).real (event T) := by
  let m := MeasurableEquiv.piCongrLeft (fun _ : Fin 8 => ℝ) (reorder π)
  have mp : MeasurePreserving m (base 8) (base 8) :=
    measurePreserving_piCongrLeft (α:=fun _ : Fin 8 => ℝ) (fun _ => gaussianReal 0 1) (reorder π)
  have me (A : Faces 4) : MeasurableSet (event A) := by
    let : MeasurableSpace (Option (Faces 4)) := ⊤
    let : MeasurableSingletonClass (Option (Faces 4)) := ⟨fun _ => trivial⟩
    exact (TypeClassifier.measurable.comp (Measurable.of_eval fun _ =>
      (measurable_pi_apply _).prodMk (measurable_pi_apply _))) (measurableSet_singleton (some A))
  have inj : Function.Injective (renamed π) := Finset.map_injective _
  have pre : m ⁻¹' event (renamed π T) = event T := by
    ext x
    change classify (raw (m x)) = some (renamed π T) ↔ classify (raw x) = some T
    dsimp only [m]
    rw [raw_reorder,classifier]
    cases classify (raw x) <;> simp [inj.eq_iff]
  simp only [measureReal_def]
  rw [←mp.measure_preimage (me _).nullMeasurableSet,pre]

end
end MostLikelyDelaunay.GaussianFourSymmetry
