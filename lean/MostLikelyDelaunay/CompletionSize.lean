-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.PolygonBoxBits
import MostLikelyDelaunay.RationalCompletion
import MostLikelyDelaunay.RationalClearanceGridBits

namespace MostLikelyDelaunay.CompletionSize

open GridCurves RationalClearanceBits

def gridBits (n : ℕ) := (n^3+2).log2+1

def budget (B n m : ℕ) :=
  let H := 33*B+50+2*(((n+m^2)^3+2).log2+1)
  (51*H+36)+(510*H+365)+2*gridBits (n+n.choose 3)+1

theorem all_coordinates (ps cs : List Point) {B : ℕ}
    (sites : ∀ p∈ps, pointBound p B) (centres : ∀ c∈cs, pointBound c B) :
    ∀ x∈RationalCompletion.run ps cs,
      pointBound x (budget B ps.toFinset.card cs.toFinset.card) := by
  let S := ps.toFinset
  let C := cs.toFinset
  let bs := RationalCompletion.boxes ps cs
  let H := 33*B+50+2*FaceHubBits.indexBits S C
  let n := S.card+S.card.choose 3
  have mono {q : ℚ} {A D : ℕ} (h : bounded q A) (k : A ≤ D) : bounded q D :=
    h.trans (Nat.pow_le_pow_right (by decide : 0<2) k)
  have each (b) (hb : b ∈ bs) : pointBound b.centre (51*H+36) ∧ bounded b.radius (510*H+365) := by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
    let vs := RationalCompletion.vertices ps d
    have vsub : vs.toFinset ⊆ S := by
      rw [show vs.toFinset = FaceCatalogue.onCircle S d from RationalCompletion.vertices_spec ps d]
      apply Finset.filter_subset
    have vb (v) (hv : v ∈ vs) := sites v (List.mem_toFinset.mp (vsub (List.mem_toFinset.mpr hv)))
    obtain ⟨cb,rb⟩ := PolygonBoxBits.build_bound cs vs B centres vb
    have indices : FaceHubBits.indexBits vs.toFinset C ≤ FaceHubBits.indexBits S C := by
      unfold FaceHubBits.indexBits
      apply Nat.add_le_add_right
      apply (Nat.le_log2 (by omega)).2
      exact (Nat.log2_self_le (by omega)).trans (Nat.add_le_add_right
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Finset.card_le_card vsub) _) 3) _)
    dsimp only [H,C] at indices ⊢
    exact ⟨⟨mono cb.1 (by omega),mono cb.2 (by omega)⟩,mono rb (by omega)⟩
  have card : S.card+bs.length ≤ n := by
    simpa [n,bs,S,RationalCompletion.boxes] using FaceCatalogue.length_bound ps cs
  have width : n^3+2 ≤ 2^(gridBits n) := Nat.lt_log2_self.le
  intro x hx
  rcases RationalClearanceGridBits.finished_bound S bs (51*H+36) (510*H+365) (gridBits n) n
    (fun b hb => (each b hb).1) (fun b hb => (each b hb).2) card width x hx with old | new
  · have inp := sites x (List.mem_toFinset.mp old)
    have grow : B ≤ budget B S.card C.card := by dsimp only [budget]; omega
    exact ⟨mono inp.1 grow,mono inp.2 grow⟩
  · exact new

end MostLikelyDelaunay.CompletionSize
