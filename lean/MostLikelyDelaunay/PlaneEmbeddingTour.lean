-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingDartTable
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace MostLikelyDelaunay.PlaneEmbeddingTour

open GridEdgeListProducer

private def segment (p : D → D) (encode : D → Arc) : ℕ → D → List Arc
  | 0,_ => []
  | k+1,u => encode u :: segment p encode k (p u)

private theorem stops (p : D → D) (encode : D → Arc) (inj : Function.Injective encode)
    (f : Arc → Arc) (step : ∀ u, f (encode u)=encode (p u)) (start : D)
    (k fuel : ℕ) (cur : D) (enough : k+1≤fuel) (last : (p^[k+1]) cur=start)
    (early : ∀ i,0 < i → i≤k → (p^[i]) cur≠start) :
    tour f (encode start) fuel (encode cur)=segment p encode (k+1) cur := by
  induction k generalizing cur fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel => have eq : p cur=start := last; simp [tour,segment,step,eq]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ne : encode (p cur) ≠ encode start :=
        fun e => early 1 (by omega) (by omega) (inj e)
      have endAt : (p^[k+1]) (p cur)=start := last
      have skip (j : ℕ) (pos : 0 < j) (bound : j≤k) : (p^[j]) (p cur)≠start := by
        exact early (j+1) (by omega) (by omega)
      simp only [tour,step,ne,ite_false,segment]
      exact congrArg (encode cur :: ·) (ih fuel (p cur) (by omega) endAt skip)

private theorem segment_iff (p : D → D) (encode : D → Arc) (k : ℕ) (u : D) (a : Arc) :
    a∈segment p encode k u ↔ ∃ i<k, encode ((p^[i]) u)=a := by
  induction k generalizing u with
  | zero => simp [segment]
  | succ k ih =>
    rw [segment,List.mem_cons,ih]
    constructor
    · rintro (eq|⟨i,lt,h⟩)
      · exact ⟨0,by omega,eq.symm⟩
      · exact ⟨i+1,by omega,h⟩
    · rintro ⟨i,lt,h⟩
      cases i with
      | zero => exact .inl h.symm
      | succ i => exact .inr ⟨i,by omega,h⟩

theorem cycle_mem [Fintype D] (p : Equiv.Perm D) (encode : D → Arc) (inj : Function.Injective encode)
    (f : Arc → Arc) (step : ∀ u,f (encode u)=encode (p u)) (fuel : ℕ) (enough : Fintype.card D≤fuel) (d : D) (a : Arc) :
    a ∈ tour f (encode d) fuel (encode d) ↔ ∃ e : D, p.SameCycle d e ∧ encode e=a := by
  classical
  have rel : Function.IsPeriodicPt (p : D→D) (orderOf p) d := by
    change ((p : D→D)^[orderOf p]) d=d
    rw [p.iterate_eq_pow,pow_orderOf_eq_one]
    rfl
  have pos:=Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos p) rel
  let k:=Function.minimalPeriod (p : D→D) d
  have cap : k≤fuel := Function.minimalPeriod_le_card.trans enough
  have hit : ((p : D→D)^[k]) d=d := Function.iterate_minimalPeriod
  have early (i : ℕ) (positive : 0 < i) (short : i<k) : ((p : D→D)^[i]) d≠d :=
    Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) short
  have order : ∃ j,k=j+1 := ⟨k-1,by change 0 < k at pos;omega⟩
  obtain ⟨j,hj⟩:=order
  have seq := stops p encode inj f step d j fuel d (by omega) (by rwa [←hj]) (fun i hi li => early i hi (by omega))
  rw [seq,segment_iff]
  constructor
  · rintro ⟨i,_,eq⟩
    refine ⟨_,?_,eq⟩
    rw [p.iterate_eq_pow]
    exact (p.sameCycle_pow_right ..).2 Equiv.Perm.SameCycle.rfl
  · rintro ⟨e,same,eq⟩
    obtain ⟨i,hi⟩:=same.exists_nat_pow_eq
    refine ⟨i%k,by rw [←hj];exact Nat.mod_lt _ pos,?_⟩
    change encode (((p : D → D)^[i % Function.minimalPeriod (p : D → D) d]) d)=a
    rw [Function.iterate_mod_minimalPeriod_eq,p.iterate_eq_pow,hi,eq]

variable {D : Type} [Fintype D] (p : Equiv.Perm D) (encode : D → Arc) (inj : Function.Injective encode)
    (f : Arc → Arc) (step : ∀ u,f (encode u)=encode (p u)) (ds : List Arc) (enough : Fintype.card D≤ds.length)

def key (f : Arc→Arc) (ds : List Arc) (u : Arc) :=
  ((tour f u ds.length u).map (fun e => ds.idxOf e)).min?.getD ds.length

include inj step enough in
theorem key_spec (d : D) :
    ∃ q : D,p.SameCycle d q ∧ key f ds (encode d)=ds.idxOf (encode q) ∧
      ∀ z,p.SameCycle d z → ds.idxOf (encode q)≤ds.idxOf (encode z) := by
  let ls := tour f (encode d) ds.length (encode d)
  have mem (e : D) (h : p.SameCycle d e) : encode e∈ls :=
    (cycle_mem p encode inj f step ds.length enough d _).2 ⟨e,h,rfl⟩
  have nonempty : ds.idxOf (encode d) ∈ ls.map ds.idxOf := List.mem_map.mpr ⟨encode d,mem d .rfl,rfl⟩
  cases eq : (ls.map ds.idxOf).min? with
  | none =>
    have nil : ls.map ds.idxOf=[] := List.min?_eq_none_iff.mp eq
    simp [nil] at nonempty
  | some z =>
    obtain ⟨here,lower⟩:=List.min?_eq_some_iff.mp eq
    obtain ⟨a,inside,az⟩:=List.mem_map.mp here
    obtain ⟨q,hq,qa⟩:=(cycle_mem p encode inj f step ds.length enough d a).1 inside
    exact ⟨q,hq,by change (ls.map ds.idxOf).min?.getD ds.length=_;rw [eq];simpa [qa] using az.symm,
      fun e he => by rw [qa,az];exact lower _ (List.mem_map.mpr ⟨_,mem e he,rfl⟩)⟩

include inj step enough in
theorem key_eq (covered : ∀ d,encode d∈ds) (d e : D) :
    key f ds (encode d)=key f ds (encode e) ↔ p.SameCycle d e := by
  obtain ⟨a,da,ma,la⟩:=key_spec p encode inj f step ds enough d
  obtain ⟨b,eb,mb,lb⟩:=key_spec p encode inj f step ds enough e
  rw [ma,mb]
  constructor
  · intro eq
    have same : a=b := inj ((List.idxOf_inj (covered a)).1 eq)
    exact da.trans (same ▸ eb.symm)
  · intro related
    exact Nat.le_antisymm (la b (related.trans eb)) (lb a (related.symm.trans da))

end MostLikelyDelaunay.PlaneEmbeddingTour
