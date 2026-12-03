-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.EmpiricalSelection

namespace MostLikelyDelaunay.Histogram
variable {T K : Type*} [DecidableEq T] [DecidableEq K]

private theorem mapped_count (code : T→K) (valid : T→Prop)
    (inj : ∀ a,valid a → ∀ b,valid b → code a=code b → a=b)
    (xs : List (Option T)) (occurs : ∀ a,some a∈xs → valid a) (a : T) (ha : valid a) :
    (xs.map (Option.map code)).count (some (code a))=xs.count (some a) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have rest:=ih (fun b h=>occurs _ (List.mem_cons_of_mem x h))
    cases x with
    | none=>simpa using rest
    | some b=>
      have hb:=occurs b (by simp)
      by_cases eq:b=a
      · subst b;simp [rest]
      · have ne:code b≠code a:=fun h=>eq (inj b hb a ha h)
        simp [ne,eq,rest]

omit [DecidableEq T] [DecidableEq K] in
private theorem map_observed (code : T→K) (xs : List (Option T)) :
    (xs.map (Option.map code)).filterMap id=(xs.filterMap id).map code := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases x <;> simpa using ih

omit [DecidableEq T] [DecidableEq K] in
private theorem map_choose (code : T→K) (valid : T→Prop) (f : T→ℕ) (g : K→ℕ)
    (agree : ∀ a,valid a → g (code a)=f a) (a : T) (xs : List T) (ha : valid a)
    (hx : ∀ x∈xs,valid x) :
    EmpiricalSelection.choose g (code a) (xs.map code)=code (EmpiricalSelection.choose f a xs) := by
  induction xs generalizing a with
  | nil=>rfl
  | cons x xs ih=>
    have good:=hx x (by simp)
    have tail : ∀ t∈xs,valid t:=fun t h=>hx t (List.mem_cons_of_mem _ h)
    simp only [List.map_cons,EmpiricalSelection.choose,agree a ha,agree x good]
    split
    · exact ih x good tail
    · exact ih a ha tail

theorem validMode_map (code : T→K) (valid : T→Prop)
    (inj : ∀ a,valid a → ∀ b,valid b → code a=code b → a=b)
    (xs : List (Option T)) (fallback : T) (hf : valid fallback)
    (hx : ∀ t,some t∈xs → valid t) :
    EmpiricalSelection.validMode (xs.map (Option.map code)) (code fallback) =
      code (EmpiricalSelection.validMode xs fallback) := by
  unfold EmpiricalSelection.validMode
  rw [map_observed]
  apply map_choose code valid _ _ (mapped_count code valid inj xs hx) fallback _ hf
  intro t ht
  obtain ⟨x,m,eq⟩:=List.mem_filterMap.mp ht
  change x=some t at eq
  exact hx t (eq ▸ m)

end MostLikelyDelaunay.Histogram
