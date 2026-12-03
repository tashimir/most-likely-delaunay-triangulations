-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputFaceBits
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

namespace MostLikelyDelaunay.BitGridInputFaceCycles

structure Pairing (n m : ℕ) where
  left : Fin m → Fin n
  right : Fin m → Fin n
  before : ∀ e, left e < right e
  tag : Fin n → Option (Fin m)
  tagged : ∀ i e, tag i=some e ↔ i=left e ∨ i=right e

namespace Pairing
variable {n m : ℕ} (P : Pairing n m)

def mate (i : Fin n) := match P.tag i with
  | none => i
  | some e => if i=P.left e then P.right e else P.left e

theorem mate_left (e : Fin m) : P.mate (P.left e)=P.right e := by
  simp [mate,(P.tagged _ e).2 (Or.inl rfl)]

theorem mate_right (e : Fin m) : P.mate (P.right e)=P.left e := by
  simp [mate,(P.tagged _ e).2 (Or.inr rfl),(P.before e).ne.symm]

theorem invol : Function.Involutive P.mate := by
  intro i
  cases h : P.tag i with
  | none =>
    have eq : P.mate i=i := by simp [mate,h]
    rw [eq,eq]
  | some e =>
    rcases (P.tagged i e).1 h with rfl|rfl
    · rw [P.mate_left,P.mate_right]
    · rw [P.mate_right,P.mate_left]

def facePerm : Equiv.Perm (Fin n) := finRotate n * Function.Involutive.toPerm P.mate P.invol

def cycleRel : Setoid (Fin n) where
  r := P.facePerm.SameCycle
  iseqv := ⟨Equiv.Perm.SameCycle.refl _,fun h => h.symm,fun h g => h.trans g⟩

abbrev Faces := Quotient P.cycleRel

instance : Finite P.Faces := Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective

noncomputable instance : Fintype P.Faces := Fintype.ofFinite _

def corner (i : Fin n) : P.Faces := Quotient.mk _ i

theorem corner_next (i : Fin n) : P.corner (finRotate n i)=P.corner (P.mate i) := by
  have eq : P.facePerm (P.mate i)=finRotate n i := by
    change finRotate n (P.mate (P.mate i))=finRotate n i
    rw [P.invol i]
  rw [←eq]; apply Quotient.sound
  exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl ..)

variable [NeZero n]

private theorem ofNat_val (i : Fin n) : Fin.ofNat n i.val=i := by
  apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt

private theorem ofNat_succ (i : Fin n) : Fin.ofNat n (i.val+1) = finRotate n i := by
  rw [finRotate_apply]; apply Fin.ext
  change (i.val+1)%n=(i.val+1%n)%n
  simp

noncomputable def tour {f : ℕ} (euler : Fintype.card P.Faces=f) : BitGridInputFaceBits.Tour n m f where
  left e := (P.left e).val
  right e := (P.right e).val
  position e := ⟨P.before e,(P.right e).isLt⟩
  tag i := if hi : i<n then P.tag ⟨i,hi⟩ else none
  tagged i e := by
    by_cases hi : i<n
    · simp only [dite_eq_left hi,P.tagged]
      constructor
      · rintro (h|h)
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (congrArg Fin.val h)
      · rintro (h|h)
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
    · simp only [dite_eq_right hi,reduceCtorEq,false_iff,not_or]
      have l := (P.left e).isLt
      have r := (P.right e).isLt
      omega
  face i := (Fintype.equivFinOfCardEq euler) (P.corner (Fin.ofNat n i))
  covered j := by
    obtain ⟨i,hi⟩ := (Fintype.equivFinOfCardEq euler).surjective j
    obtain ⟨k,rfl⟩ := Quotient.mk_surjective i
    exact ⟨k.val,k.isLt.le,by rw [ofNat_val]; exact hi⟩
  closes := by simp [Fin.ofNat]
  straight i hi h := by
    simp only [dite_eq_left hi] at h
    have eq : P.mate ⟨i,hi⟩=⟨i,hi⟩ := by simp [mate,h]
    apply congrArg
    change P.corner (Fin.ofNat n ((⟨i,hi⟩:Fin n).val+1))=P.corner (Fin.ofNat n (⟨i,hi⟩:Fin n).val)
    rw [ofNat_succ,ofNat_val]
    simpa only [eq] using P.corner_next ⟨i,hi⟩
  paired e := by
    constructor
    · apply congrArg
      rw [ofNat_val,ofNat_succ]
      simpa only [P.mate_left] using P.corner_next (P.left e)
    · apply congrArg
      rw [ofNat_val,ofNat_succ]
      simpa only [P.mate_right] using P.corner_next (P.right e)

theorem euler_no_alternation (euler : Fintype.card P.Faces=m+1) (e h : Fin m) :
    ¬(P.left e<P.left h ∧ P.left h<P.right e ∧ P.right e<P.right h) :=
  (P.tour euler).no_alternating e h

end Pairing
end MostLikelyDelaunay.BitGridInputFaceCycles
