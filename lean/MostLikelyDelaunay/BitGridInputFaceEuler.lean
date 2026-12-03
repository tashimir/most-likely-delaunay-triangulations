-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputFaceCycles

namespace MostLikelyDelaunay.BitGridInputFaceCycles.Pairing

variable {n m : ℕ} (P : Pairing n m)

def Noncrossing : Prop := ∀ e h, ¬(P.left e < P.left h ∧ P.left h < P.right e ∧ P.right e < P.right h)

private def band (e : Fin m) (i : Fin n) := decide (P.left e < i ∧ i ≤ P.right e)

private theorem rotate_band (e : Fin m) (i : Fin n) :
    P.band e ((finRotate n) i) = decide (P.left e ≤ i ∧ i < P.right e) := by
  have val : ((finRotate n) i).val=(i.val+1)%n := by
    rw [finRotate_apply]; change (i.val+1%n)%n=(i.val+1)%n; simp
  unfold band
  change decide ((P.left e).val < ((finRotate n) i).val ∧ ((finRotate n) i).val ≤ (P.right e).val) =
    decide ((P.left e).val ≤ i.val ∧ i.val < (P.right e).val)
  rw [val]
  by_cases h : i.val+1<n
  · rw [Nat.mod_eq_of_lt h]
    apply Bool.eq_iff_iff.mpr; simp
  · have eq : i.val+1=n := by have := i.isLt; omega
    rw [eq,Nat.mod_self]
    simp; have := (P.right e).isLt; omega

private theorem band_mate (e : Fin m) (nc : P.Noncrossing) (i : Fin n) :
    P.band e (finRotate n i)=P.band e (P.mate i) := by
  rw [P.rotate_band]
  cases ht : P.tag i with
  | none =>
    have ne : i≠P.left e ∧ i≠P.right e := by
      have u := P.tagged i e
      rw [ht] at u
      simpa using u
    simp only [mate,ht,band]
    apply Bool.eq_iff_iff.mpr; simp
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1 ne.1.symm,h.2.le⟩,
      fun h => ⟨h.1.le,lt_of_le_of_ne h.2 ne.2⟩⟩
  | some h =>
    by_cases eq : h=e
    · subst h
      rcases (P.tagged i e).1 ht with rfl|rfl
      · simp [P.mate_left,band,P.before]
      · simp [P.mate_right,band]
    · have dis : ∀ u, (u=P.left h ∨ u=P.right h) → (u=P.left e ∨ u=P.right e) → False := by
        intro u hu hq
        have x := (P.tagged u h).2 hu
        have y := (P.tagged u e).2 hq
        exact eq (Option.some.inj (x.symm.trans y))
      have ac : P.left e≠P.left h := fun hh => dis _ (.inl rfl) (.inl hh.symm)
      have bc : P.right e≠P.left h := fun hh => dis _ (.inl rfl) (.inr hh.symm)
      have ad : P.left e≠P.right h := fun hh => dis _ (.inr rfl) (.inl hh.symm)
      have bd : P.right e≠P.right h := fun hh => dis _ (.inr rfl) (.inr hh.symm)
      have fwd := nc e h
      have bwd := nc h e
      have el := P.before e
      have hl := P.before h
      rcases (P.tagged i h).1 ht with rfl|rfl
      · rw [P.mate_left]; unfold band
        apply Bool.eq_iff_iff.mpr; simp; omega
      · rw [P.mate_right]; unfold band
        apply Bool.eq_iff_iff.mpr; simp; omega

private theorem in_orbit {A B : Type} (p : Equiv.Perm A) (g : A → B) (h : ∀ a, g (p a)=g a)
    {i j} (same : p.SameCycle i j) : g i=g j := by
  obtain ⟨k,rfl⟩ := same
  have inv (q : A) : g (p⁻¹ q)=g q := (h (p⁻¹ q)).symm.trans (congrArg g (p.apply_symm_apply q))
  have all (k : ℤ) (a : A) : g ((p^k) a)=g a := by
    induction k using Int.induction_on generalizing a with
    | zero => simp
    | succ t ih => rw [zpow_add,zpow_one,Equiv.Perm.mul_apply,ih,h]
    | pred t ih => rw [zpow_sub,zpow_one,Equiv.Perm.mul_apply,ih,inv]
  exact (all _ _).symm

private theorem agree {i j} (nc : P.Noncrossing) (eq : P.corner i=P.corner j) (e : Fin m) :
    P.band e i=P.band e j := by
  apply in_orbit P.facePerm (P.band e) _ (Quotient.exact eq)
  intro z
  change P.band e (finRotate n (P.mate z))=P.band e z
  simpa only [P.invol z] using P.band_mate e nc (P.mate z)

variable [NeZero n]

private def representative : Option (Fin m) → Fin n
  | none => 0
  | some e => finRotate n (P.left e)

private theorem witness_true (e : Fin m) : P.band e (P.representative (some e))=true := by
  change P.band e (finRotate n (P.left e))=true
  rw [P.rotate_band]; simp [P.before]

private theorem witness_zero (e : Fin m) : P.band e (P.representative none)=false := by
  simp [band,representative]

private theorem witness_separates {e h : Fin m} (order : P.left e < P.left h) :
    P.band h (P.representative (some e))=false := by
  change P.band h (finRotate n (P.left e))=false
  rw [P.rotate_band]; simp [order.not_ge]

theorem noncrossing_euler (nc : P.Noncrossing) : Fintype.card P.Faces=m+1 := by
  classical
  let reps : Option (Fin m) → P.Faces := fun t => P.corner (P.representative t)
  have inj : Function.Injective reps := by
    intro s t eq
    have agrees (e) := P.agree nc eq e
    cases s with
    | none =>
      cases t with
      | none => rfl
      | some e => have d := agrees e; rw [P.witness_true,P.witness_zero] at d; contradiction
    | some e =>
      cases t with
      | none => have d := agrees e; rw [P.witness_true,P.witness_zero] at d; contradiction
      | some h =>
        rcases lt_trichotomy (P.left e) (P.left h) with lt|equal|gt
        · have d := agrees h; rw [P.witness_true,P.witness_separates lt] at d; contradiction
        · have q := (P.tagged _ e).2 (Or.inl rfl)
          have w := (P.tagged _ h).2 (Or.inl equal)
          exact q.symm.trans w
        · have d := agrees e; rw [P.witness_true,P.witness_separates gt] at d; contradiction
  have lower : m+1 ≤ Fintype.card P.Faces := by simpa using Fintype.card_le_of_injective reps inj
  have bound := Fintype.card_le_of_injective _ (P.tour rfl).encode_injective
  have upper : 2^(Fintype.card P.Faces) ≤ (2:ℕ)^(m+1) := by
    simpa [pow_succ,mul_comm] using bound
  exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp upper) lower

theorem euler_iff_noncrossing : Fintype.card P.Faces=m+1 ↔ P.Noncrossing :=
  ⟨fun h e f => P.euler_no_alternation h e f,P.noncrossing_euler⟩

end MostLikelyDelaunay.BitGridInputFaceCycles.Pairing
