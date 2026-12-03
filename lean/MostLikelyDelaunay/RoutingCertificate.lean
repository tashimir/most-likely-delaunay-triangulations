-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.RoutingInput
import MostLikelyDelaunay.CellRealizationCycle

namespace MostLikelyDelaunay.RoutingCertificate

open OrthogonalVisibility VisibilityOutline RoutingInput CellRealization

def clear? {n m : ℕ} (D : Bars n m) : Bool :=
  decide (∀ v, D.left v≤D.right v) &&
  decide (∀ e,D.level (D.low e)<D.level (D.high e)) &&
  decide (∀ e,D.left (D.low e)≤D.column e ∧ D.column e≤D.right (D.low e)) &&
  decide (∀ e,D.left (D.high e)≤D.column e ∧ D.column e≤D.right (D.high e)) &&
  decide (∀ e v,v≠D.low e → v≠D.high e → D.level (D.low e)≤D.level v →
    D.level v≤D.level (D.high e) → D.right v<D.column e ∨ D.column e<D.left v)

theorem clear_iff {n m : ℕ} (D : Bars n m) : clear? D=true ↔ Clear D := by
  simp only [clear?,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨a,b,c,d,e⟩,
    fun h => ⟨⟨⟨⟨h.order,h.upwards⟩,h.lowerHits⟩,h.upperHits⟩,h.avoids⟩⟩

def represents? {n m : ℕ} (D : Bars n m) (G : Edges n m) : Bool :=
  decide (∀ e, (D.low e=(G e).1 ∧ D.high e=(G e).2) ∨ (D.low e=(G e).2 ∧ D.high e=(G e).1))

theorem represents_iff {n m : ℕ} (D : Bars n m) (G : Edges n m) :
    represents? D G=true ↔ Represents D G := by simp [represents?,Represents]

def joined : Bars 10 15 where
  left v := ([0,0,6,0,18] : List ℕ)[v.val%5]?.getD 0
  right v := ([18,8,14,18,25] : List ℕ)[v.val%5]?.getD 0
  level v := (([0,2,4,6,3] : List ℕ)[v.val%5]?.getD 0)+8*((v.val/5:ℕ):ℚ)
  column e := if e.val=14 then 25 else ([3,10,18,18,7,1,12] : List ℕ)[e.val%7]?.getD 0
  low e := if e.val=14 then 4 else
    Fin.ofNat 10 ((([0,0,0,4,1,1,2] : List ℕ)[e.val%7]?.getD 0)+5*(e.val/7):ℕ)
  high e := if e.val=14 then 9 else
    Fin.ofNat 10 ((([1,2,4,3,2,3,3] : List ℕ)[e.val%7]?.getD 0)+5*(e.val/7):ℕ)

set_option maxRecDepth 8192 in
theorem joined_clear : Clear joined := (clear_iff joined).mp (by decide +kernel)

theorem joined_cubic : DegreeThree joined := by unfold DegreeThree; decide

theorem only_crossing : ∀ e : Fin 15, (joined.low e).val<5 ∧ 5≤(joined.high e).val ↔ e.val=14 := by
  decide

end MostLikelyDelaunay.RoutingCertificate
