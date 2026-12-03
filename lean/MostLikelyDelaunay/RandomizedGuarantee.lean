-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.Coded
import MostLikelyDelaunay.Constant

namespace MostLikelyDelaunay.RandomizedGuarantee
open MeasureTheory Relative FairCoins RandomizedSolver Reduction DecoderBits

def Guarantee (ν : Measure ℂ) (rate : ℕ→ℝ) (p : Coded.Algorithm) : Prop :=
  ∀ {n : ℕ} (y : Fin n→GridCurves.Point),Function.Injective y →
    GenericPosition.general (Finset.univ.image y) → ∀ top : Faces n, Modal ν y top →
    let s:=Coded.solver p
    let xs:=List.ofFn y
    (2:ℚ)/3 ≤ (count (fun t:Tape (coins s xs) =>
      ∃ (fs : List Face) (T : Faces n),(output s xs t).val=some fs ∧
        rate n*probability ν y top≤probability ν y T ∧
        faceSet fs=T.map (DecoderFaces.carry (DecoderOracle.number n)) ∧
        (fs.map DecoderBits.set).Nodup):ℚ)/(2:ℚ)^(coins s xs)

theorem guarantee_iff (ν : Measure ℂ) [IsProbabilityMeasure ν] (rate : ℕ→ℝ)
    (hr : ∀ n,0≤rate n) (p : Coded.Algorithm) :
    Guarantee ν rate p ↔ Accurate ν rate (Coded.solver p) := by
  constructor
  · intro h n y inj gen
    obtain ⟨top,modal⟩:=Reduction.exists_mode ν y
    apply ((twoThirds_iff_probability _).2 (h y inj gen top modal)).mono
    rintro t ⟨fs,T,eq,factor,rep,nd⟩
    exact ⟨fs,eq,T,(relative_to_maximum ν y (hr n) modal T).2 factor,rep,nd⟩
  · intro h n y inj gen top modal
    apply (twoThirds_iff_probability _).1
    apply (h y inj gen).mono
    rintro t ⟨fs,eq,T,quality,rep,nd⟩
    exact ⟨fs,T,eq,(relative_to_maximum ν y (hr n) modal T).1 quality,rep,nd⟩

end MostLikelyDelaunay.RandomizedGuarantee
