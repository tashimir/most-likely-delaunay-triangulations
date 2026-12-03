-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutGrid
import Mathlib.Tactic.FinCases

namespace MostLikelyDelaunay.GridRealizer

open RoutingInput PlaneLayoutGrid

variable {n m : ℕ}

structure Ranks (g : Edges n m) where
  rank : Fin 3 → Fin n → Fin n
  vertex : ∀ {v z : Fin n}, z≠v → ∃ i, rank i v<rank i z
  edge : ∀ (e : Fin m) {z}, z≠(g e).1 → z≠(g e).2 →
    ∃ i, rank i (g e).1<rank i z ∧ rank i (g e).2<rank i z

namespace Ranks

variable {g : Edges n m}

def lift (r : Ranks g) (v : Fin n) (i : Fin 3) : ℕ := 4^(r.rank i v).val

def coord (r : Ranks g) (v : Fin n) (i : Fin 3) : ℕ := 4^n + r.lift v i-r.lift v 2

theorem coord_eq (r : Ranks g) (v : Fin n) (i : Fin 3) :
    (r.coord v i : ℚ) = (4:ℚ)^n+r.lift v i-r.lift v 2 := by
  have h : r.lift v 2≤4^n := Nat.pow_le_pow_right (by decide) (r.rank 2 v).isLt.le
  unfold coord
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl

theorem coord_cap (r : Ranks g) (v : Fin n) (i : Fin 3) : r.coord v i≤2*4^n := by
  have h : r.lift v i≤4^n := Nat.pow_le_pow_right (by decide) (r.rank i v).isLt.le
  unfold coord; omega

def L (r : Ranks g) (a b : Fin n) (s : ℚ) (i : Fin 3) := mix (r.lift a i) (r.lift b i) s

def Q (r : Ranks g) (a b : Fin n) (s : ℚ) (i : Fin 3) := mix (r.coord a i) (r.coord b i) s

theorem Q_eq (r : Ranks g) (a b : Fin n) (s : ℚ) (i : Fin 3) :
    r.Q a b s i=(4:ℚ)^n+r.L a b s i-r.L a b s 2 := by
  unfold Q L mix; rw [coord_eq,coord_eq]; ring

def Separates (r : Ranks g) (a b : Fin n) : Prop :=
  ∀ z, z≠a → z≠b → ∃ i, r.rank i a<r.rank i z ∧ r.rank i b<r.rank i z

theorem singleton (r : Ranks g) (v : Fin n) : r.Separates v v := by
  intro z h _
  obtain ⟨i,hi⟩ := r.vertex h
  exact ⟨i,hi,hi⟩

private theorem leap (r : Ranks g) {a z : Fin n} {i : Fin 3}
    (h : r.rank i a<r.rank i z) : 4*(r.lift a i : ℚ)≤r.lift z i := by
  have e := Nat.pow_le_pow_right (by decide : 0<4) (Nat.succ_le_of_lt h)
  change 4^(r.rank i a).val.succ≤4^(r.rank i z).val at e
  rw [pow_succ,Nat.mul_comm] at e
  exact_mod_cast e

private theorem old_small (r : Ranks g) {a b z : Fin n} {s : ℚ} (s0 : 0≤s) (s1 : s≤1)
    {i : Fin 3} (ha : r.rank i a < r.rank i z) (hb : r.rank i b < r.rank i z) :
    2*r.L a b s i < r.lift z i := by
  have h1 := mul_le_mul_of_nonneg_left (r.leap ha) (sub_nonneg.mpr s1)
  have h2 := mul_le_mul_of_nonneg_left (r.leap hb) s0
  have zpos : 0<(r.lift z i : ℚ) := by unfold lift; positivity
  unfold L mix
  nlinarith only [h1,h2,zpos]

private theorem dominant (r : Ranks g) (a b : Fin n) {s : ℚ} (s0 : 0≤s) (s1 : s≤1) :
    ∃ z, (z=a ∨ z=b) ∧ ∀ i, (r.lift z i : ℚ)≤2*r.L a b s i := by
  by_cases h : 2*s≤1
  · refine ⟨a,Or.inl rfl,fun i => ?_⟩
    have l := mul_nonneg (show 0≤1-2*s by linarith) (Nat.cast_nonneg (α:=ℚ) (r.lift a i))
    have u := mul_nonneg s0 (Nat.cast_nonneg (α:=ℚ) (r.lift b i))
    unfold L mix
    nlinarith only [l,u]
  · refine ⟨b,Or.inr rfl,fun i => ?_⟩
    have l := mul_nonneg (sub_nonneg.mpr s1) (Nat.cast_nonneg (α:=ℚ) (r.lift a i))
    have u := mul_nonneg (show 0≤2*s-1 by linarith) (Nat.cast_nonneg (α:=ℚ) (r.lift b i))
    unfold L mix
    nlinarith only [l,u]

private theorem larger_at (r : Ranks g) {a b c d : Fin n} (ab : r.Separates a b)
    (dis : ∀ z, z=c ∨ z=d → z≠a ∧ z≠b)
    {s t : ℚ} (s0 : 0≤s) (s1 : s≤1) (t0 : 0≤t) (t1 : t≤1) :
    ∃ i, r.L a b s i<r.L c d t i := by
  obtain ⟨z,hz,hi⟩ := r.dominant c d t0 t1
  obtain ⟨na,nb⟩ := dis z hz
  obtain ⟨i,ai,bi⟩ := ab z na nb
  exact ⟨i,by linarith only [r.old_small s0 s1 ai bi,hi i]⟩

theorem projected_apart (r : Ranks g) {a b c d : Fin n} (ab : r.Separates a b) (cd : r.Separates c d)
    (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    {s t : ℚ} (s0 : 0≤s) (s1 : s≤1) (t0 : 0≤t) (t1 : t≤1)
    (same : ∀ i, r.Q a b s i=r.Q c d t i) : False := by
  obtain ⟨i,lt⟩ := r.larger_at ab (fun z h => h.elim (fun e => e ▸ ⟨ac.symm,bc.symm⟩)
    (fun e => e ▸ ⟨ad.symm,bd.symm⟩)) s0 s1 t0 t1
  obtain ⟨j,gt⟩ := r.larger_at cd (fun z h => h.elim (fun e => e ▸ ⟨ac,ad⟩)
    (fun e => e ▸ ⟨bc,bd⟩)) t0 t1 s0 s1
  have ei := same i; have ej := same j
  rw [Q_eq,Q_eq] at ei ej
  linarith

end Ranks

end MostLikelyDelaunay.GridRealizer
