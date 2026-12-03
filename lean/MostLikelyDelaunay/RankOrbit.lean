-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.Reduction
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Perm

namespace MostLikelyDelaunay.RankOrbit
open Reduction Finset

abbrev Labels (n : ℕ) := Equiv.Perm (Fin n)
def relabel {n : ℕ} (g : Labels n) (F : Faces n) := F.image (fun f=>f.image g)

scoped instance labelsAction (n : ℕ) : MulAction (Labels n) (Faces n) where
  smul:=relabel
  one_smul F :=by change relabel 1 F=F; simp [relabel]
  mul_smul g h F :=by
    change relabel (g*h) F=relabel g (relabel h F)
    simp [relabel,Finset.image_image,Function.comp_def]

open scoped RankOrbit
def third {n : ℕ} (F : Faces n) (a b c : Fin n) := ({a,b,c}:Finset (Fin n))∈F
def boundary {n : ℕ} (F : Faces n) (a b : Fin n) := a≠b ∧ ∃! c,third F a b c

inductive FromEdge {n : ℕ} (F : Faces n) (a b : Fin n) : Fin n → Prop
  | first : FromEdge F a b a
  | second : FromEdge F a b b
  | one {u v w} : FromEdge F a b u → FromEdge F a b v →
      (∀ z, third F u v z ↔ z=w) → FromEdge F a b w
  | across {u v w x} : FromEdge F a b u → FromEdge F a b v → FromEdge F a b w →
      x≠w → (∀ z,third F u v z ↔ z=w ∨ z=x) → FromEdge F a b x

private theorem map_third {n : ℕ} {F : Faces n} (g : MulAction.stabilizer (Labels n) F)
    {u v w} (face : third F u v w) : third F (g.val u) (g.val v) (g.val w) := by
  have eqn : relabel g.val F=F :=g.property
  unfold third
  apply (congrArg (fun Q:Faces n=>{g.val u,g.val v,g.val w}∈Q) eqn).mp
  exact Finset.mem_image.mpr ⟨{u,v,w},face,by simp⟩

private theorem map_boundary {n : ℕ} {F : Faces n} (g : MulAction.stabilizer (Labels n) F)
    {a b} (h:boundary F a b) : boundary F (g.val a) (g.val b) := by
  obtain ⟨ne,c,face,only⟩:=h
  refine ⟨g.val.injective.ne ne,g.val c,map_third g face,?_⟩
  intro z hz
  have pull:=map_third g⁻¹ hz
  change third F (g.val.symm (g.val a)) (g.val.symm (g.val b)) (g.val.symm z) at pull
  simp only [Equiv.symm_apply_apply] at pull
  exact (g.val.apply_symm_apply z).symm.trans (congrArg g.val (only _ pull))

theorem fixed {n : ℕ} {F : Faces n} (g : MulAction.stabilizer (Labels n) F)
    {a b u} (ha : g.val a=a) (hb : g.val b=b) (path : FromEdge F a b u) : g.val u=u := by
  induction path with
  | first=>exact ha
  | second=>exact hb
  | @one u v w _ _ incidence iu iv=>
    have h:=map_third g ((incidence w).2 rfl)
    rw [iu,iv] at h
    exact (incidence _).1 h
  | @across u v w x _ _ _ xw incidence iu iv iw=>
    have h:=map_third g ((incidence x).2 (Or.inr rfl))
    rw [iu,iv] at h
    exact ((incidence _).1 h).resolve_left (fun e=>xw (g.val.injective (e.trans iw.symm)))

theorem stabilizer_bound {n : ℕ} {F : Faces n} {a b : Fin n}
    (start : boundary F a b) (connected : ∀ u,FromEdge F a b u)
    (two : ∀ i,∃ l r,∀ j,boundary F i j → j=l ∨ j=r) :
    Nat.card (MulAction.stabilizer (Labels n) F) ≤ 2*n := by
  classical
  choose l r choices using two
  let code (g:MulAction.stabilizer (Labels n) F) : Fin n×Bool := (g.val a,decide (g.val b=l (g.val a)))
  have inj : Function.Injective code := by
    intro f g eqn
    have xa : f.val a=g.val a :=congrArg Prod.fst eqn
    have tag : decide (f.val b=l (f.val a))=decide (g.val b=l (g.val a)) :=congrArg Prod.snd eqn
    rw [xa] at tag
    have aa:=choices _ _ (map_boundary f start)
    rw [xa] at aa
    have bb:=choices _ _ (map_boundary g start)
    have xb : f.val b=g.val b :=by grind
    have fa : (g⁻¹*f).val a=a :=g.val.symm_apply_eq.mpr xa
    have fb : (g⁻¹*f).val b=b :=g.val.symm_apply_eq.mpr xb
    apply Subtype.ext
    apply Equiv.ext
    intro u
    exact g.val.symm_apply_eq.mp (fixed (g⁻¹*f) fa fb (connected u))
  simpa [Nat.card_eq_fintype_card,Nat.mul_comm] using Nat.card_le_card_of_injective code inj

theorem orbit_bound {n : ℕ} {F : Faces n} {a b : Fin n}
    (start : boundary F a b) (connected : ∀ u,FromEdge F a b u)
    (two : ∀ i,∃ l r,∀ j,boundary F i j → j=l ∨ j=r) :
    n.factorial ≤ 2*n*Nat.card (MulAction.orbit (Labels n) F) := by
  classical
  have ord:=MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G:=Labels n) F
  have bound:=stabilizer_bound start connected two
  simp only [←Nat.card_eq_fintype_card] at ord
  have group : Nat.card (Labels n)=n.factorial := by simp [Labels,Nat.card_eq_fintype_card,Fintype.card_perm]
  rw [←group,←ord,Nat.mul_comm (2*n)]
  exact Nat.mul_le_mul_left _ bound

end MostLikelyDelaunay.RankOrbit
