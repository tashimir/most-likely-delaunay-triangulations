-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.CandidateTemplate

namespace MostLikelyDelaunay.Suitable
open GridEdgeListProducer GridSparseLabels SingleConstruction Enumerated CandidateTemplate
open OrthogonalVisibility Probability MeasureTheory DyadicScales

def budget (raw : List Arc) := 96643*((names raw).length+1)^3+(encoded raw).length+1
def threshold (c d : ℚ) (K M : ℕ) := min (d*c*(Enumerated.scale (K*Nat.clog 2 (M+1)))^2/8) (1/2)
noncomputable def limit (γ c : ℚ) (K a M : ℕ) :=
  TailScales.cutoff a γ ((c:ℝ)*DyadicScales.scale (K*Nat.clog 2 (M+1))/2)

def CertifiedBlock {raw : List Arc} {cap : ℕ} (A : Template raw)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : Block cap) (β : ℚ) : Prop :=
  CandidateDecoding.Certified μ (GridForest.graph (encoded raw)) (cycle A.D (t b)) (marked A.D A.contacts)
    (bridges A.D A.contacts (u b)) (field b) β

theorem constants (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ} (family : CandidateDecoding.PolynomialFamily μ 2 γ) :
    ∃ (γ' c d : ℚ) (K a : ℕ), 0<γ' ∧ 0<c ∧ 0<d ∧
      ∀ raw : List Arc,∀ A : Template raw, Degree raw → Simple raw → Fin (names raw).length →
      let M:=budget raw
      let cap:=limit γ' c K a M
      let β:=threshold c d K M
      0<β ∧ β≤1/2 ∧ ∃ b : Block cap, CertifiedBlock A μ b β := by
  obtain ⟨γ',c,d,K,a,hγ,_,hc,hd,_,_,all⟩:=certified_drawings μ family
  refine ⟨γ',c,d,K,a,hγ,hc,hd,?_⟩
  intro raw A deg simple v M cap β
  have size : Fintype.card (Sigma (Id A.D))+(encoded raw).length≤96643*((names raw).length+1)^3 :=
    (cell_count A.D).le.trans A.size
  have lo : 1≤M := by dsimp [M,budget];omega
  obtain ⟨_,_,j,k,h⟩:=all M lo
  obtain ⟨i,mem,good⟩:=h (encoded raw) A.D A.contacts A.rep (input_simple _ simple)
    ((GridSparseLabels.cubic_iff _).2 (input_degree _ deg)) v (by dsimp [M,budget];omega) (by dsimp [M,budget];omega)
  obtain ⟨b,lt,hit⟩:=List.mem_iff_getElem.mp ((listed cap _).2 mem)
  let z : Block cap:=⟨b,lt⟩
  have index : (table cap).get z=(j,k,i) := hit
  have dy : 0<Enumerated.scale (K*Nat.clog 2 (M+1)) := by dsimp [Enumerated.scale];positivity
  have pos : 0<β := by apply lt_min <;> positivity
  refine ⟨pos,min_le_right ..,z,?_⟩
  unfold CertifiedBlock t u field CandidateTemplate.j CandidateTemplate.k num
  rw [index]
  simp only [cast_scale]
  apply CandidateDecoding.weaken _ _ _ _ _ _ good
  have le : β≤d*c*(Enumerated.scale (K*Nat.clog 2 (M+1)))^2/8 := min_le_left ..
  rw [←cast_scale]
  exact_mod_cast le

end MostLikelyDelaunay.Suitable
