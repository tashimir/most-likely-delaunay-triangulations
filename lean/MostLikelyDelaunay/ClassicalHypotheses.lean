-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.MachineModel
import MostLikelyDelaunay.OneCallDecision
import MostLikelyDelaunay.ClassicalSubsetSumVerifier

namespace MostLikelyDelaunay.ClassicalHypotheses
open Classes ClassesNative

abbrev IndependentSetHard : Prop := NativeHard MachineModel.basis OneCallDecision.yes

abbrev SubsetSumHard : Prop := ClassicalSubsetSum.SubsetSumHard

structure Classical : Prop where
  independentSet : IndependentSetHard
  subsetSum : SubsetSumHard

theorem independentSetHard_iff_words : IndependentSetHard ↔
    ∀ L∈NativeNP,∃ f : WordMachine.Machine,
      (∀ w,ClassesEncoding.Legal (WordMachine.execute f w []).val) ∧
      ∀ x,x∈L ↔ Verify.Yes (ClassesEncoding.decode (WordMachine.execute f x []).val).val.1
        (ClassesEncoding.decode (WordMachine.execute f x []).val).val.2 := by
  have key : ∀ (f : MachineModel.MapCode) (x : WordMachine.Word),
      OneCallDecision.yes ((MachineModel.basis.toGraph f).run x).val ↔
        Verify.Yes (ClassesEncoding.decode (WordMachine.execute f.val x []).val).val.1
          (ClassesEncoding.decode (WordMachine.execute f.val x []).val).val.2 := by
    intro f x
    obtain ⟨e1,e2⟩:=Prod.ext_iff.mp
      (ClassesEncoding.graph_data (WordKernel.wordMap f.val) f.property x)
    dsimp only at e1 e2
    change Verify.Yes
      ((ClassesEncoding.toGraph (WordKernel.wordMap f.val) f.property).run x).val.1.raw
      ((ClassesEncoding.toGraph (WordKernel.wordMap f.val) f.property).run x).val.2 ↔ _
    rw [e1,e2];rfl
  constructor
  · intro h L hL
    obtain ⟨f,hf⟩:=h L hL
    exact ⟨f.val,f.property,fun x=>(hf x).trans (key f x)⟩
  · intro h L hL
    obtain ⟨f,legal,hf⟩:=h L hL
    exact ⟨⟨f,legal⟩,fun x=>(hf x).trans (key ⟨f,legal⟩ x).symm⟩

theorem subsetSum_mem_nativeNP : ClassicalSubsetSum.SubsetSum∈NativeNP :=
  ClassicalSubsetSumVerifier.mem_nativeNP

theorem subsetSumHard_iff_complete :
    SubsetSumHard ↔ ClassicalSubsetSumVerifier.NativeComplete ClassicalSubsetSum.SubsetSum :=
  ClassicalSubsetSumVerifier.complete_iff_hard.symm

end MostLikelyDelaunay.ClassicalHypotheses
