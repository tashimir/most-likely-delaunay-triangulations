-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.FaceCostRational

namespace MostLikelyDelaunay.PolynomialBounds
open FaceCost

def Bound {X : Type*} (n f : X → ℕ) : Prop := ∃ p : P, ∀ x, f x ≤ p.atN (n x)

variable {X : Type*} {n f g h : X → ℕ}

theorem input (n : X→ℕ) : Bound n n := ⟨.var, fun _=>le_rfl⟩
theorem const (n : X→ℕ) (v : ℕ) : Bound n (fun _=>v) := ⟨.k v,fun _=>le_rfl⟩
theorem Bound.weaken (a : Bound n f) (b : ∀ x, g x≤f x) : Bound n g := by
  obtain ⟨p,hp⟩:=a
  exact ⟨p,fun x=>(b x).trans (hp x)⟩

theorem Bound.add (a : Bound n f) (b : Bound n g) : Bound n (fun x=>f x+g x) := by
  obtain ⟨p,hp⟩:=a
  obtain ⟨q,hq⟩:=b
  exact ⟨.plus p q,fun x=>Nat.add_le_add (hp x) (hq x)⟩

theorem Bound.mul (a : Bound n f) (b : Bound n g) : Bound n (fun x=>f x*g x) := by
  obtain ⟨p,hp⟩:=a
  obtain ⟨q,hq⟩:=b
  exact ⟨.times p q,fun x=>Nat.mul_le_mul (hp x) (hq x)⟩

theorem Bound.applyP (a : Bound n f) (p : P) : Bound n (fun x => p.atN (f x)) := by
  obtain ⟨q,hq⟩:=a
  exact ⟨.comp p q,fun x => p.monotone (hq x)⟩

theorem of_power (h : ∃ c d : ℕ, ∀ x, f x ≤ c*(n x+1)^d) : Bound n f := by
  obtain ⟨c,d,h⟩:=h
  exact ⟨.times (.k c) (powP (.plus .var (.k 1)) d),fun x=>by simpa only [P.atN,powP_at] using h x⟩

theorem Bound.power (a : Bound n f) : ∃ c d : ℕ,∀ x,f x≤c*(n x+1)^d := by
  obtain ⟨p,h⟩:=a
  obtain ⟨c,d,hp⟩:=p.power
  exact ⟨c,d,fun x=>(h x).trans (hp _)⟩

theorem Bound.after {Y : Type*} {m g : Y→ℕ} (a : Bound m g) (u : X→Y)
    (b : Bound n (fun x=>m (u x))) : Bound n (fun x=>g (u x)) := by
  obtain ⟨p,hp⟩:=a
  exact (b.applyP p).weaken (fun x => hp (u x))

end MostLikelyDelaunay.PolynomialBounds
