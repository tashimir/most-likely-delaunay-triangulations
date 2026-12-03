-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.BitArithmeticWords
import Mathlib.Logic.Relation

namespace MostLikelyDelaunay.GridForest

variable {V : Type*} [DecidableEq V]

abbrev Edges (V : Type*) := List (V × V)

def Reach (E : Edges V) (x y : V) := Relation.EqvGen (fun a b => (a,b) ∈ E) x y

omit [DecidableEq V] in
theorem reach_mono {E D : Edges V} (sub : ∀ e ∈ E, e ∈ D) {x y : V} (path : Reach E x y) :
    Reach D x y := by
  induction path with
  | rel x y h => exact .rel _ _ (sub _ h)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ h k => exact .trans _ _ _ h k

def rename (a b x : V) := if x=a then b else x

theorem rename_eq (a b x y : V) : rename a b x=rename a b y ↔
    x=y ∨ (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  unfold rename
  split <;> split <;> grind

def representative : Edges V → V → V
  | [], x => x
  | (a,b)::rs, x => rename a b (representative rs x)

structure Output (V : Type*) where
  rules : Edges V
  tree : Edges V
  chords : Edges V

def splitEdges : Edges V → Output V
  | [] => ⟨[],[],[]⟩
  | e::es =>
    let p := splitEdges es
    let a := representative p.rules e.1
    let b := representative p.rules e.2
    if a=b then ⟨p.rules,p.tree,e::p.chords⟩
    else ⟨(a,b)::p.rules,e::p.tree,p.chords⟩

inductive Forest : Edges V → Prop
  | nil : Forest []
  | join (e : V × V) (es : Edges V) : Forest es → ¬Reach es e.1 e.2 → Forest (e::es)

def Classes (E : Edges V) (f : V → V) := ∀ x y, f x=f y ↔ Reach E x y

private theorem extend_classes (e : V × V) (es : Edges V) (f : V → V) (ok : Classes es f) :
    Classes (e::es) (rename (f e.1) (f e.2) ∘ f) := by
  intro x y
  let lift {u v} (h : Reach es u v) : Reach (e::es) u v :=
    reach_mono (fun _ mem => .tail _ mem) h
  have edge : Reach (e::es) e.1 e.2 := .rel _ _ (by simp)
  constructor
  · intro eq
    rcases (rename_eq ..).mp eq with eq | ⟨l,r⟩ | ⟨l,r⟩
    · exact lift ((ok ..).mp eq)
    · exact .trans _ _ _ (lift ((ok ..).mp l)) (.trans _ _ _ edge (.symm _ _ (lift ((ok ..).mp r))))
    · exact .trans _ _ _ (lift ((ok ..).mp l)) (.trans _ _ _ (.symm _ _ edge) (.symm _ _ (lift ((ok ..).mp r))))
  · intro path
    induction path with
    | rel a b h =>
      rcases List.mem_cons.mp h with eq | old
      · have l := congrArg Prod.fst eq
        have r := congrArg Prod.snd eq
        apply (rename_eq ..).mpr
        exact Or.inr (Or.inl ⟨congrArg f l,congrArg f r⟩)
      · exact congrArg (rename (f e.1) (f e.2)) ((ok ..).mpr (.rel _ _ old))
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k

omit [DecidableEq V] in
private theorem initial : Classes ([] : Edges V) id := by
  intro x y
  constructor
  · rintro rfl; exact .refl _
  · intro path
    induction path with
    | rel _ _ h => simp at h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k

theorem correct (es : Edges V) :
    let p := splitEdges es
    Forest p.tree ∧ Classes p.tree (representative p.rules) ∧ Classes es (representative p.rules) := by
  induction es with
  | nil => exact ⟨.nil,initial,initial⟩
  | cons e es ih =>
    let p := splitEdges es
    let f := representative p.rules
    obtain ⟨acyc,tree,allEdges⟩ := ih
    have whole := extend_classes e es f allEdges
    by_cases eq : f e.1=f e.2
    · have unchanged : rename (f e.1) (f e.2) ∘ f=f := by
        funext z
        change (if f z=f e.1 then f e.2 else f z)=f z
        split <;> grind
      rw [unchanged] at whole
      simpa only [splitEdges,show representative (splitEdges es).rules e.1=
        representative (splitEdges es).rules e.2 from eq,ite_true] using
          (show Forest p.tree ∧ Classes p.tree f ∧ Classes (e::es) f from ⟨acyc,tree,whole⟩)
    · have disconnected : ¬ Reach p.tree e.1 e.2 := fun h => eq ((tree ..).mpr h)
      have t := extend_classes e p.tree f tree
      have hne : representative (splitEdges es).rules e.1 ≠ representative (splitEdges es).rules e.2 := eq
      have eqRep : representative ((f e.1,f e.2)::p.rules) = rename (f e.1) (f e.2) ∘ f := funext (fun _ => rfl)
      simp only [splitEdges,ite_eq_right hne]
      rw [eqRep]
      exact
        (show Forest (e::p.tree) ∧ Classes (e::p.tree) (rename (f e.1) (f e.2) ∘ f) ∧
          Classes (e::es) (rename (f e.1) (f e.2) ∘ f) from ⟨.join _ _ acyc disconnected,t,whole⟩)

theorem spanning (es : Edges V) (u v : V) :
    Reach (splitEdges es).tree u v ↔ Reach es u v :=
  ((correct es).2.1 u v).symm.trans ((correct es).2.2 u v)

theorem partition (es : Edges V) :
    ((splitEdges es).tree++(splitEdges es).chords).Perm es := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    by_cases h : representative (splitEdges es).rules e.1 = representative (splitEdges es).rules e.2
    · simp only [splitEdges,ite_eq_left h]
      exact (List.perm_middle ..).trans (List.Perm.cons e ih)
    · simpa only [splitEdges,ite_eq_right h,List.cons_append] using List.Perm.cons e ih

end MostLikelyDelaunay.GridForest
