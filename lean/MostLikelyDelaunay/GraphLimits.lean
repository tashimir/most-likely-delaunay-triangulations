-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.MachineModel
import Mathlib.Tactic.DeriveEncodable

namespace MostLikelyDelaunay.GraphLimits
open WordMachine FaceCost

deriving instance Encodable for Motion
deriving instance Encodable for Edit
deriving instance Encodable for Rule

private def coding (m : Machine) : Σ n : ℕ,List (Rule n) × ℕ := ⟨m.states,m.rules,m.exponent⟩

private theorem inj_code : Function.Injective coding := by
  rintro ⟨s,a,d⟩ ⟨t,b,e⟩ h
  cases h
  rfl

private def code (m : Machine) : Word := List.replicate (Encodable.encode (coding m)) false

private theorem unique_code : Function.Injective code := by
  intro p q h
  have len:=congrArg List.length h
  simp only [code,List.length_replicate] at len
  exact inj_code (Encodable.encode_injective len)

private noncomputable def diagonal (w : Word) : Bool := by
  classical
  exact if h : ∃m,code m=w then !((execute h.choose w []).val.headD false) else false

private theorem self (m : Machine) :
    diagonal (code m)=!((execute m (code m) []).val.headD false) := by
  classical
  have h : ∃p,code p=code m:=⟨m,rfl⟩
  simp only [diagonal,dite_eq_left h,unique_code h.choose_spec]

theorem insufficient_meter :
    ∃ a : Code Word Bool,∀ m : Machine,∃ w,(execute m w []).val.headD false≠a.val w := by
  classical
  refine ⟨⟨diagonal,fun _=>1,.k 2,fun _=>le_rfl⟩,fun m=>⟨code m,?_⟩⟩
  change _≠diagonal (code m)
  rw [self]
  cases (execute m (code m) []).val.headD false <;> decide

end MostLikelyDelaunay.GraphLimits
