-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputFaceCycles
import MostLikelyDelaunay.GridFaceContraction

namespace MostLikelyDelaunay.BitGridInputFirstReturn

variable {D T A : Type}

def edgeRel (p : D → D) : Setoid D := Relation.EqvGen.setoid (fun x y => p x=y)

abbrev Classes (p : D → D) := Quotient (edgeRel p)

def mark (p : D → D) (x : D) : Classes p := Quotient.mk _ x

theorem same_step (p : D → D) (x : D) : mark p x=mark p (p x) :=
  Quotient.sound (Relation.EqvGen.rel _ _ rfl)

theorem invariant (p : D → D) (value : D → A) (same : ∀ x, value x=value (p x))
    {a b} (eq : (edgeRel p).r a b) : value a=value b := by
  induction eq with
  | rel x y h => exact h ▸ same x
  | refl _ => rfl
  | symm x y _ h => exact h.symm
  | trans x y z _ _ h g => exact h.trans g

inductive First (p : D → D) (read : D → Option T) (target : T) : D → Prop where
  | here (d : D) (tag : read d=some target) : First p read target d
  | more (d : D) (tag : read d=none) (tail : First p read target (p d)) : First p read target d

namespace First
variable {p : D → D} {read : D → Option T}
theorem unique {a b : T} {d} (left : First p read a d) (right : First p read b d) : a=b := by
  induction left with
  | here d ht =>
    cases right with
    | here d hq => exact Option.some.inj (ht.symm.trans hq)
    | more d hq _ => simp [ht] at hq
  | more d ht _ ih =>
    cases right with
    | here d hq => simp [ht] at hq
    | more d _ rest => exact ih rest

theorem reaches {name : T → D} (decode : ∀ d t, read d=some t → d=name t)
    {t : T} {d : D} (seg : First p read t d) : mark p d=mark p (name t) := by
  induction seg with
  | here d h => rw [decode _ _ h]
  | more d _ _ ih => exact (same_step p d).trans ih

theorem of_iterate (p : D → D) (read : D → Option T) (d : D) (k : ℕ) (t : T)
    (visit : read ((p^[k]) d)=some t) : ∃ j, First p read j d := by
  induction k generalizing d with
  | zero => exact ⟨t,.here _ visit⟩
  | succ k ih =>
    cases h : read d with
    | some u => exact ⟨u,.here _ h⟩
    | none =>
      obtain ⟨j,seg⟩ := ih (p d) (by simpa only [Function.iterate_succ_apply] using visit)
      exact ⟨j,.more _ h seg⟩

end First

structure System (p : D → D) (q : T → T) where
  read : D → Option T
  name : T → D
  identifies : ∀ d t, read d=some t ↔ d=name t
  eventually : ∀ d, ∃ k t, read ((p^[k]) d)=some t
  follows : ∀ t, First p read (q t) (p (name t))

namespace System

variable {p : D → D} {q : T → T} (S : System p q)

private theorem lives (d : D) : ∃ j, First p S.read j d := by
  obtain ⟨k,t,h⟩ := S.eventually d
  exact First.of_iterate p S.read _ _ _ h

noncomputable def nextHit (d : D) : T := Classical.choose (S.lives d)

theorem hit (d : D) : First p S.read (S.nextHit d) d := Classical.choose_spec (S.lives d)

theorem hit_name (t : T) : S.nextHit (S.name t)=t :=
  (S.hit _).unique (.here _ ((S.identifies _ _).2 rfl))

theorem origin_step (d : D) : mark q (S.nextHit d)=mark q (S.nextHit (p d)) := by
  cases h : S.read d with
  | none => rw [(S.hit d).unique (.more _ h (S.hit (p d)))]
  | some t =>
    obtain rfl := (S.identifies _ _).1 h
    rw [S.hit_name, (S.hit _).unique (S.follows t)]
    exact same_step q t

theorem return_step (t : T) : mark p (S.name t)=mark p (S.name (q t)) :=
  (same_step p (S.name t)).trans ((S.follows t).reaches (fun d j => (S.identifies d j).1))

noncomputable def equivalence : Classes p ≃ Classes q where
  toFun := Quotient.lift (fun d => mark q (S.nextHit d)) (fun _ _ => invariant _ _ S.origin_step)
  invFun := Quotient.lift (fun t => mark p (S.name t)) (fun _ _ => invariant _ _ S.return_step)
  left_inv a := Quotient.inductionOn a fun d => ((S.hit d).reaches (fun h j => (S.identifies h j).1)).symm
  right_inv b := Quotient.inductionOn b fun t => congrArg (mark q) (S.hit_name t)

end System

theorem orbit_agrees (p : Equiv.Perm D) {d e} :
    (edgeRel (p : D → D)).r d e ↔ p.SameCycle d e := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact h ▸ Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl ..)
    | refl x => exact Equiv.Perm.SameCycle.refl ..
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih jh => exact ih.trans jh
  · rintro ⟨k,rfl⟩
    have eq (k : ℤ) (x : D) : mark (p : D → D) x=mark p ((p^k) x) := by
      induction k using Int.induction_on generalizing x with
      | zero => simp
      | succ j ih => rw [zpow_add,zpow_one,Equiv.Perm.mul_apply]; exact (same_step p x).trans (ih (p x))
      | pred j ih =>
        rw [zpow_sub,zpow_one,Equiv.Perm.mul_apply]
        exact ((same_step p (p⁻¹ x)).trans (congrArg (mark p) (p.apply_symm_apply x))).symm.trans (ih (p⁻¹ x))
    exact Quotient.exact (eq k d)

noncomputable def originalFaces {n m : ℕ} (P : BitGridInputFaceCycles.Pairing n m)
    (p : D → D) (S : System p (P.facePerm : Fin n → Fin n)) : Classes p ≃ P.Faces :=
  S.equivalence.trans (Quotient.congrRight (fun _ _ => orbit_agrees P.facePerm))

end MostLikelyDelaunay.BitGridInputFirstReturn
