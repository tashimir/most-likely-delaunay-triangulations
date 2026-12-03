-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.WidthMarked
import MostLikelyDelaunay.GeometryFieldSigns

namespace MostLikelyDelaunay.VaryingFields
open OrthogonalVisibility Probability GeometryLabels GeometryFields
open GeometryRays CellRealization GridCurves RationalClearanceBits

def atSlot {D : Bars n m} (θ : Fin n→ℚ) : Slots D→ℚ
  | .inr (.inl q) => -θ q.1
  | _ => 0

def atCell {D : Bars n m} (θ : Fin n→ℚ) : Cells D→ℚ
  | .inl q => -θ q.1
  | .inr _ => 0

def localShift {D : Bars n m} (H : GridCellContactModel.Contacts D) (t u : ℚ)
    (θ : Fin n→ℚ) (a : Slots D) : Point := offset H t u (atSlot θ a) a

theorem frozen {D : Bars n m} (H : GridCellContactModel.Contacts D) (t u : ℚ)
    (θ : Fin n→ℚ) (q : Cells D) (i : Fin 4) :
    localShift H t u θ (slot H q i)=offset H t u (atCell θ q) (slot H q i) :=by
  cases q <;> fin_cases i <;> simp [localShift,atCell,atSlot,slot,offset,amount]

def allShifts {D : Bars n m} (H : GridCellContactModel.Contacts D) {J I : Type*}
    [Fintype J] [DecidableEq I] (t u : J→ℚ) (θ : J→Fin n→ℚ) (lab : J→Slots D→I) (i : I) : Point :=
  ∑ a : J × Slots D, if lab a.1 a.2=i then localShift H (t a.1) (u a.1) (θ a.1) a.2 else 0

theorem matched {D : Bars n m} (H : GridCellContactModel.Contacts D) {J I : Type*}
    [Fintype J] [DecidableEq I] (t u : J→ℚ) (θ : J→Fin n→ℚ) (lab : J→Slots D→I)
    (inj : Function.Injective (fun p : Σ _ : J,Slots D => lab p.1 p.2)) (b : J) (a : Slots D) :
    allShifts H t u θ lab (lab b a)=localShift H (t b) (u b) (θ b) a :=by
  classical
  have single (p : J × Slots D) : lab p.1 p.2=lab b a ↔ p=(b,a) := by
    rcases p with ⟨j,v⟩
    constructor
    · intro equal
      have same : (⟨j,v⟩ : Σ _ : J,Slots D)=⟨b,a⟩:=inj equal
      cases same
      rfl
    · exact fun e=>congrArg (fun w : J × Slots D => lab w.1 w.2) e
  simp [allShifts,single]

theorem skipped {D : Bars n m} (H : GridCellContactModel.Contacts D) {J I : Type*}
    [Fintype J] [DecidableEq I] (t u : J→ℚ) (θ : J→Fin n→ℚ) (lab : J→Slots D→I)
    (i : I) (absent : ∀ b a,lab b a≠i) : allShifts H t u θ lab i=0 :=by
  simp [allShifts,absent]

theorem bounded_shifts {D : Bars n m} (H : GridCellContactModel.Contacts D) {J I : Type*}
    [Fintype J] [DecidableEq I] (t u : J→ℚ) (θ : J→Fin n→ℚ) (lab : J→Slots D→I)
    (inj : Function.Injective (fun p : Σ _ : J,Slots D => lab p.1 p.2)) {B : ℕ}
    (fields : ∀ j v,bounded (θ j v) B)
    (points : ∀ b a,pointBound (site (actualCell D (t b) (u b) (owner D a).1) (owner D a).2) B)
    (i : I) : pointBound (allShifts H t u θ lab i) (3*B+2) :=by
  have z : bounded 0 B:=CompletionBudget.bounded_mono (show bounded (0:ℚ) 0 by unfold bounded;decide +kernel) (Nat.zero_le B)
  by_cases hit : ∃ b a,lab b a=i
  · obtain ⟨b,a,rfl⟩:=hit
    rw [matched H t u θ lab inj]
    apply WidthMarked.slot_offset _ _ _ _ _ _ (points b a)
    rcases a with (v|v)|(v|(e|e)) <;> first | exact z | simpa only [atSlot,bounded,RationalClearance.height,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,Int.natAbs_neg] using fields b v.1
  · push Not at hit
    rw [skipped _ _ _ _ _ _ hit]
    exact ⟨CompletionBudget.bounded_mono z (by omega),CompletionBudget.bounded_mono z (by omega)⟩

theorem radial_small {D : Bars n m} (H : GridCellContactModel.Contacts D) {J I : Type*}
    [Fintype J] [DecidableEq I] (t u : J→ℚ) (θ : J→Fin n→ℚ) (lab : J→Slots D→I)
    (inj : Function.Injective (fun p : Σ _ : J,Slots D => lab p.1 p.2))
    (fields : ∀ b v,|θ b v|<1/2) (i : I) : ‖complexOf (allShifts H t u θ lab i)‖<1/2 :=by
  by_cases hit : ∃ b a,lab b a=i
  · obtain ⟨b,a,rfl⟩:=hit
    rw [matched _ _ _ _ _ inj]
    dsimp only [localShift]
    rw [offset_eq,norm_smul,direction_unit,mul_one,Real.norm_eq_abs]
    have cap : |amount H (atSlot (θ b) a) a|<1/2 :=by
      rcases a with (v|v)|(v|(e|e)) <;> simp only [amount,atSlot] <;> try norm_num
      split <;> simp_all
    have twice: |amount H (atSlot (θ b) a) a| * 2<1 := (lt_div_iff₀ (by norm_num)).mp cap
    apply (lt_div_iff₀ (by norm_num)).mpr
    exact_mod_cast twice
  · push Not at hit
    rw [skipped _ _ _ _ _ _ hit]
    rw [show complexOf 0=(0:ℂ) by apply Complex.ext <;> norm_num [complexOf]]
    norm_num

end MostLikelyDelaunay.VaryingFields
