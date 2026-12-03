-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskParity
import Mathlib.Data.Fintype.EquivFin

namespace MostLikelyDelaunay.GridDiskCycleColours

open SimpleGraph GridDiskParity

structure GraphData (V E : Type*) where
  ends : E → V × V
  star : V → List E
  nodup : ∀ v,(star v).Nodup
  atVertex : ∀ v e, e∈star v ↔ v=(ends e).1 ∨ v=(ends e).2
  uniqueEdge : Function.Injective (fun e => s((ends e).1,(ends e).2))

variable {V E : Type*} [Fintype V] [DecidableEq E] (G : GraphData V E)

def GraphData.Even (w : E → Bool) := ∀ v,parity w (G.star v)=false

theorem determined (T : SimpleGraph V) (hf : T.IsAcyclic) (a b : E → Bool)
    (ha : G.Even a) (hb : G.Even b)
    (agreement : ∀ e,¬ T.Adj (G.ends e).1 (G.ends e).2 → a e=b e) : a=b := by
  let w (e : E) := xor (a e) (b e)
  have even : G.Even w := fun v => by rw [show parity w _=_ from parity_diff a b _, ha v,hb v]; rfl
  let marked (u v : V) := ∃ e, s(u,v)=s((G.ends e).1,(G.ends e).2) ∧ w e=true
  have tree (u v : V) (m : marked u v) : T.Adj u v := by
    obtain ⟨e,h,hit⟩ := m
    have live : T.Adj (G.ends e).1 (G.ends e).2 := by
      by_contra absent
      have same := agreement e absent
      change xor (a e) (b e)=true at hit
      rw [same,Bool.xor_self] at hit; contradiction
    obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩ := Sym2.eq_iff.mp h
    · exact live
    · exact live.symm
  have another (u v : V) (m : marked u v) : ∃ z,z≠u ∧ marked v z := by
    obtain ⟨e,he,hit⟩ := m
    have ve : e∈G.star v := (G.atVertex _ _).2 (by rcases Sym2.eq_iff.mp he with h|h; exact .inr h.2; exact .inl h.2)
    obtain ⟨j,hj,ne,markedj⟩ := another_mark w _ (G.nodup v) (even v) e ve hit
    have get {z} (pair : s(v,z)=s((G.ends j).1,(G.ends j).2)) : z≠u ∧ marked v z := by
      refine ⟨?_,j,pair,markedj⟩
      rintro rfl
      exact ne (G.uniqueEdge (pair.symm.trans (Sym2.eq_swap.trans he)))
    rcases (G.atVertex _ _).1 hj with left|right
    · exact ⟨(G.ends j).2,get (by rw [left])⟩
    · exact ⟨(G.ends j).1,get (by rw [right]; exact Sym2.eq_swap)⟩
  have off := forest_rigidity T hf marked tree another
  funext e
  have z : w e≠true := fun hit => off _ _ ⟨e,rfl,hit⟩
  dsimp [w] at z
  simpa using z

def jump {F : Type*} (sides : E → F × F) (c : F → Bool) : E → Bool :=
  fun e => xor (c (sides e).1) (c (sides e).2)

private theorem transport_bit {a b c d : Bool} (h : a=b) (k : xor a c=xor b d) : c=d := by
  subst b
  cases a <;> cases c <;> cases d <;> simp_all

theorem cycle_colours {f k : ℕ} (sides : E → Fin f × Fin f) (base : Fin f)
    (T : SimpleGraph V) (hf : T.IsAcyclic) (cotree : Fin k → E)
    (covers : ∀ e, ¬T.Adj (G.ends e).1 (G.ends e).2 → ∃ i,cotree i=e)
    (euler : f=k+1) (localEven : ∀ c,G.Even (jump sides c))
    (dual : ∀ u v, Relation.EqvGen (fun x y => ∃ e,sides e=(x,y)) u v)
    (w : E → Bool) (hw : G.Even w) : ∃ c,jump sides c=w := by
  let code (c : Fin f → Bool) : Bool × (Fin k → Bool) := (c base,fun i => jump sides c (cotree i))
  have injective : Function.Injective code := by
    intro a b h
    have seed : a base=b base := congrArg Prod.fst h
    have diff : jump sides a=jump sides b := determined G T hf _ _ (localEven a) (localEven b)
      (fun e he => by obtain ⟨i,rfl⟩ := covers _ he; exact congrFun (congrArg Prod.snd h) i)
    have congruent {x y} (edge : Relation.EqvGen (fun x y => ∃ e,sides e=(x,y)) x y) :
        (a x=b x ↔ a y=b y) := by
      induction edge with
      | rel x y eq =>
        obtain ⟨e,eq⟩ := eq
        have same := congrFun diff e
        simp only [jump,eq] at same
        exact ⟨fun h => transport_bit h same,fun h => transport_bit h
          (by rwa [Bool.xor_comm (a y),Bool.xor_comm (b y)])⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ l r => exact l.trans r
    exact funext (fun v => (congruent (dual base v)).mp seed)
  have card : Fintype.card (Fin f → Bool)=Fintype.card (Bool × (Fin k → Bool)) := by
    simp [euler,pow_succ,Nat.mul_comm]
  obtain ⟨c,h⟩ := (Fintype.bijective_iff_injective_and_card code).2 ⟨injective,card⟩ |>.2 (false,fun i => w (cotree i))
  refine ⟨c,determined G T hf _ _ (localEven _) hw ?_⟩
  intro e he
  obtain ⟨i,rfl⟩ := covers _ he
  exact congrFun (congrArg Prod.snd h) i

end MostLikelyDelaunay.GridDiskCycleColours
