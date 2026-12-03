-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridTriangularCollar
import Mathlib.Logic.Relation

namespace MostLikelyDelaunay.GridTriangularCollar
open Side Node

variable {D V F : Type*} (M : MapData D V F)

abbrev Orbit {A : Type*} (f : A → A) := Relation.EqvGen (fun p q => f p=q)

private theorem once {A : Type*} (f : A → A) (x : A) : Orbit f x (f x) :=
  .rel _ _ rfl

private theorem lift_orbit {A B : Type*} {f : A → A} {g : B → B} (u : A → B)
    (h : ∀ x, Orbit g (u x) (u (f x))) {a b : A} (ab : Orbit f a b) :
    Orbit g (u a) (u b) := by
  induction ab with
  | rel a b eq => exact eq ▸ h a
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

def incidentDart : D × Side → Node D D D
  | (d,ab) => old d
  | (d,bc) | (d,ac') => old (M.rev d)
  | (d,ca) | (d,cb) | (d,cc') => corner d
  | (d,c'c) | (d,c'h) => corner (M.step d)
  | (d,hc) => hub d

def referenceDart : Node D D D → D × Side
  | old d => (d,ab)
  | corner d => (d,ca)
  | hub d => (d,hc)

def label : Node D D D → Node V D F
  | old d => old (M.tail d)
  | corner d => corner d
  | hub d => hub (M.face d)

theorem label_incident (p : D × Side) : label M (incidentDart M p)=start M p := by
  obtain ⟨d,s⟩ := p
  cases s <;> rfl

private theorem to_reference (p : D × Side) :
    Orbit (around M) p (referenceDart (incidentDart M p)) := by
  obtain ⟨d,s⟩ := p
  have h {p q : D × Side} {k : ℕ} (h : (around M)^[k] p=q) : Orbit (around M) p q := by
    subst q
    induction k with
    | zero => exact .refl _
    | succ k ih => rw [Function.iterate_succ_apply']; exact .trans _ _ _ ih (once _ _)
  have g {p q : D × Side} {k : ℕ} (hk : (around M)^[k] q=p) : Orbit (around M) p q :=
    .symm _ _ (h hk)
  cases s
  case ab | ca | hc => exact .refl _
  case bc => apply g (k:=1); simp [around,next,turn,opposite,referenceDart,incidentDart,M.reverse_reverse]
  case ac' => apply g (k:=2); simp [Function.iterate_succ_apply',around,next,turn,opposite,referenceDart,incidentDart,M.reverse_reverse]
  case cb => exact once _ _
  case cc' => exact h (k:=2) rfl
  case c'c => apply g (k:=1); simp [around,next,turn,opposite,referenceDart,incidentDart]
  case c'h => apply g (k:=2); simp [Function.iterate_succ_apply',around,next,turn,opposite,referenceDart,incidentDart]

theorem vertex_orbit
    (atVertex : ∀ d e, M.tail d=M.tail e → Orbit (fun a => M.step (M.rev a)) d e)
    (atFace : ∀ d e, M.face d=M.face e → Orbit M.step d e)
    (p q : D × Side) (same : start M p=start M q) : Orbit (around M) p q := by
  have hu := to_reference M p
  have hv := to_reference M q
  apply Relation.EqvGen.trans _ _ _ hu
  refine Relation.EqvGen.trans _ _ _ ?_ (Relation.EqvGen.symm _ _ hv)
  rw [←label_incident,←label_incident] at same
  generalize incidentDart M p=a at *
  generalize incidentDart M q=b at *
  cases a <;> cases b <;> simp only [label,reduceCtorEq,Node.old.injEq,Node.hub.injEq,Node.corner.injEq] at same
  case old.old d e =>
    refine lift_orbit (fun x => (x,ab)) (fun x => ?_) (atVertex d e same)
    exact .trans _ _ _ (once _ _) (.trans _ _ _ (once _ _) (once _ _))
  case corner.corner => subst_vars; exact .refl _
  case hub.hub d e =>
    refine lift_orbit (fun x => (x,hc)) (fun x => ?_) (atFace d e same)
    apply Relation.EqvGen.symm
    simpa only [hub_rotation,Equiv.symm_apply_apply] using once (around M) (M.step x,hc)

theorem no_short_face (tail : D → V) (rev step : D ≃ D)
    (revrev : ∀ d, rev (rev d)=d) (nextTail : ∀ d, tail (step d)=tail (rev d))
    (simple : ∀ d e, tail d=tail e → tail (rev d)=tail (rev e) → d=e)
    (turns : ∀ d, step d≠rev d) (d : D) : step (step d)≠d := by
  intro h
  apply turns d
  exact simple _ _ (nextTail d) (by rw [←nextTail,h,revrev])

end MostLikelyDelaunay.GridTriangularCollar
