-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Prod

namespace MostLikelyDelaunay.ChargeCount

theorem le_pool {α β : Type*} [DecidableEq α] [DecidableEq β]
    (pool : Finset α) (D : Finset β) (sites : β → Finset α)
    (sub : ∀ d∈D, sites d ⊆ pool) (size : ∀ d∈D, 2≤(sites d).card)
    (dir : β → α → Bool)
    (unique : ∀ d∈D, ∀ e∈D, ∀ p∈sites d, p∈sites e → dir d p=dir e p → d=e) :
    D.card ≤ pool.card := by
  let entries : Finset (Σ _ : β, α) := D.sigma sites
  let charge := fun e : (Σ _ : β, α) => (e.2,dir e.1 e.2)
  have lower : 2*D.card ≤ entries.card := by
    change _ ≤ (D.sigma sites).card
    rw [Finset.card_sigma]
    calc
      _ = ∑ _ ∈ D, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum size
  have upper : entries.card ≤ (pool ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn charge
    · rintro ⟨d,p⟩ he
      obtain ⟨hd,hp⟩ := Finset.mem_sigma.mp he
      exact Finset.mem_product.mpr ⟨sub d hd hp,Finset.mem_univ _⟩
    · rintro ⟨d,p⟩ hd ⟨e,q⟩ he heq
      have ep : p=q := congrArg Prod.fst heq
      subst q
      obtain ⟨ind,insd⟩ := Finset.mem_sigma.mp hd
      obtain ⟨ine,inse⟩ := Finset.mem_sigma.mp he
      have ed := unique d ind e ine p insd inse (congrArg Prod.snd heq)
      subst e
      rfl
  rw [Finset.card_product] at upper
  change entries.card ≤ pool.card*2 at upper
  omega

theorem with_endpoints {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (D : Finset β) {left right : α} (hl : left∈S) (hr : right∈S)
    (distinct : left≠right) (sites : β → Finset α) (sub : ∀ d∈D, sites d ⊆ S)
    (avoid : ∀ d∈D, left∉sites d ∧ right∉sites d) (size : ∀ d∈D, 2≤(sites d).card)
    (dir : β → α → Bool)
    (unique : ∀ d∈D, ∀ e∈D, ∀ p∈sites d, p∈sites e → dir d p=dir e p → d=e) :
    D.card+2 ≤ S.card := by
  let pool := (S.erase left).erase right
  have into (d) (hd : d∈D) : sites d ⊆ pool := by
    intro p hp
    obtain ⟨noL,noR⟩ := avoid d hd
    exact Finset.mem_erase.mpr ⟨fun e => noR (e ▸ hp),
      Finset.mem_erase.mpr ⟨fun e => noL (e ▸ hp),sub d hd hp⟩⟩
  have h := le_pool pool D sites into size dir unique
  have first := Finset.card_erase_add_one hl
  have second := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨distinct.symm,hr⟩ : right∈S.erase left)
  change D.card ≤ ((S.erase left).erase right).card at h
  omega

end MostLikelyDelaunay.ChargeCount
