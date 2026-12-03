-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Hom.Set
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

namespace MostLikelyDelaunay.RankPermutations

abbrev Colour := Bool × Bool
abbrev Colouring (n : ℕ) := Fin n → Colour

def increasing (a : Colour) : Bool := xor a.1 a.2
def orderValue {n : ℕ} (a : Colour) (i : Fin n) := if increasing a then i else i.rev

theorem value_injective {n : ℕ} (a : Colour) : Function.Injective (orderValue (n:=n) a) := by
  intro i j h
  unfold orderValue at h
  split at h
  · exact h
  · simpa using congrArg Fin.rev h

def Runs {n : ℕ} (a : Colouring n) (σ : Equiv.Perm (Fin n)) :=
  ∀ t : Colour, StrictMono (fun x : {i // a i=t} => orderValue t (σ x.val))

def rankColours {n : ℕ} (a : Colouring n) (σ : Equiv.Perm (Fin n)) : Colouring n :=
  fun y=>a (σ.symm y)

theorem fixed_injective {n : ℕ} {a : Colouring n} {σ τ : Equiv.Perm (Fin n)}
    (hs : Runs a σ) (ht : Runs a τ) (eqn : rankColours a σ=rankColours a τ) : σ=τ := by
  have same (y : Fin n) : a (σ.symm y)=a (τ.symm y) := congrFun eqn y
  apply Equiv.ext
  intro x
  let t:=a x
  have image (ρ π : Equiv.Perm (Fin n))
      (h : ∀ y,a (ρ.symm y)=a (π.symm y)) :
      Set.range (fun z:{i // a i=t}=>orderValue t (ρ z.val)) ⊆
        Set.range (fun z:{i // a i=t}=>orderValue t (π z.val)) := by
    rintro _ ⟨z,rfl⟩
    have col:=h (ρ z)
    rw [Equiv.symm_apply_apply] at col
    exact ⟨⟨π.symm (ρ z),col.symm.trans z.property⟩,by simp⟩
  have eqr := (hs t).eq_of_range_eq (ht t)
    (Set.Subset.antisymm (image σ τ same) (image τ σ (fun y=>(same y).symm)))
  exact value_injective t (congrFun eqr ⟨x,rfl⟩)

abbrev admissible (n : ℕ) := {σ : Equiv.Perm (Fin n) // ∃ a : Colouring n, Runs a σ}
noncomputable instance (n : ℕ) : Fintype (admissible n) := Fintype.ofFinite _

theorem card_fixed {n : ℕ} (a : Colouring n) :
    (Nat.card {σ : Equiv.Perm (Fin n) // Runs a σ})≤4^n := by
  classical
  have h:=Nat.card_le_card_of_injective (fun σ : {σ : Equiv.Perm (Fin n) // Runs a σ} =>
    rankColours a σ.val) (fun x y eqn=>Subtype.ext (fixed_injective x.property y.property eqn))
  simpa [Colouring,Colour,Nat.card_eq_fintype_card] using h

theorem card_all (n : ℕ) : Fintype.card (admissible n) ≤16^n := by
  classical
  let f (σ : admissible n) : Colouring n × Colouring n :=
    (σ.property.choose,rankColours σ.property.choose σ.val)
  have inj : Function.Injective f := by
    intro σ τ eqn
    have col : σ.property.choose=τ.property.choose :=congrArg Prod.fst eqn
    have e : rankColours σ.property.choose σ.val=rankColours τ.property.choose τ.val :=
      congrArg Prod.snd eqn
    rw [col] at e
    exact Subtype.ext (fixed_injective (col ▸ σ.property.choose_spec) τ.property.choose_spec e)
  have h:=Fintype.card_le_of_injective f inj
  simpa [Colouring,Colour,←mul_pow] using h

theorem uniform_bound (n : ℕ) :
    (Fintype.card (admissible n):ℝ)/(Fintype.card (Equiv.Perm (Fin n)):ℝ) ≤
      (16:ℝ)^n/n.factorial := by
  simp only [Fintype.card_perm,Fintype.card_fin]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_all n) (by positivity)

end MostLikelyDelaunay.RankPermutations
