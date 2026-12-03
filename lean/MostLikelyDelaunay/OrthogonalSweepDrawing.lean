-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.OrthogonalSweep
import MostLikelyDelaunay.RoutingInput

namespace MostLikelyDelaunay.OrthogonalSweep

open OrthogonalVisibility RoutingInput

structure Schedule (n m : ℕ) where
  row : Fin n → Fin n
  low : Fin m → Fin n
  high : Fin m → Fin n
  events : Fin n → Event (Fin m)
  ports : Fin n → Fin m × Fin m × Fin m

def eventAt {n m} (S : Schedule n m) (v : Fin n) := S.events (S.row v)
def touches {n m} (S : Schedule n m) (e : Fin m) (v : Fin n) := S.low e=v ∨ S.high e=v
def port {m} (p : Fin m × Fin m × Fin m) (e : Fin m) := e=p.1 ∨ e=p.2.1 ∨ e=p.2.2

structure Scheduled {n m} (S : Schedule n m) (G : Edges n m) : Prop where
  represents : ∀ e, (S.low e=(G e).1 ∧ S.high e=(G e).2) ∨ (S.low e=(G e).2 ∧ S.high e=(G e).1)
  rows : Function.Injective S.row
  up : ∀ e, S.row (S.low e)<S.row (S.high e)
  valid : Valid [] [] (List.ofFn S.events)
  ports : ∀ e v, touches S e v ↔ port (S.ports v) e
  ends : ∀ e v, touches S e v → e∈incident (eventAt S v)
  through : ∀ e v, S.row (S.low e)<S.row v → S.row v<S.row (S.high e) →
    e∈(eventAt S v).west ∨ e∈(eventAt S v).east

def orderList {n m} (S : Schedule n m) := columns [] (List.ofFn S.events)
def col {n m} (S : Schedule n m) (e : Fin m) : ℚ := ((orderList S).idxOf e:ℕ)
def minCol {n m} (S : Schedule n m) (v : Fin n) :=
  let p := S.ports v
  min (col S p.1) (min (col S p.2.1) (col S p.2.2))
def maxCol {n m} (S : Schedule n m) (v : Fin n) :=
  let p := S.ports v
  max (col S p.1) (max (col S p.2.1) (col S p.2.2))

def drawing {n m} (S : Schedule n m) : Bars n m :=
  ⟨minCol S,maxCol S,fun v => ((S.row v).val:ℚ),col S,S.low,S.high⟩

private theorem idx_strict {E : Type} [DecidableEq E] {a b : E} {xs : List E}
    (u : xs.Nodup) (sub : [a,b].Sublist xs) : xs.idxOf a<xs.idxOf b := by
  induction xs with
  | nil => simp at sub
  | cons c xs ih =>
    obtain ⟨fr,ut⟩ := List.nodup_cons.mp u
    cases sub with
    | cons _ h =>
      have neA : c≠a := fun eq => fr (eq ▸ h.subset (by simp))
      have neB : c≠b := fun eq => fr (eq ▸ h.subset (by simp))
      simpa [List.idxOf_cons,neA,neB,Ne.symm neA,Ne.symm neB] using ih ut h
    | cons_cons _ h =>
      have neB : a≠b := fun eq => fr (eq ▸ List.singleton_sublist.mp h)
      simp [neB]

private theorem across {E : Type} [DecidableEq E] {a b : E} {xs ys all : List E}
    (u : all.Nodup) (sub : (xs++ys).Sublist all) (ha : a∈xs) (hb : b∈ys) :
    all.idxOf a<all.idxOf b :=
  idx_strict u (((List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hb)).trans sub)

theorem embedding {n m} {S : Schedule n m} {G : Edges n m} (H : Scheduled S G) :
    Clear (drawing S) ∧ Represents (drawing S) G := by
  refine ⟨?_,H.represents⟩
  obtain ⟨u,_,sl⟩ := order ([]:List (Fin m)) [] [] _ H.valid .slnil (by simp) (by simp)
  change (orderList S).Nodup at u
  have localSlice (v : Fin n) : (slice (eventAt S v)).Sublist (orderList S) :=
    sl _ (List.mem_ofFn.mpr ⟨S.row v,rfl⟩)
  have hits {e v} (h : touches S e v) : minCol S v ≤ col S e ∧ col S e ≤ maxCol S v := by
    rcases (H.ports e v).mp h with rfl|rfl|rfl <;> simp [minCol,maxCol]
  constructor
  · intro v
    exact (min_le_left ..).trans (le_max_left ..)
  · intro e; change ((S.row (S.low e)).val:ℚ)<((S.row (S.high e)).val:ℚ)
    exact_mod_cast H.up e
  · intro e; exact hits (Or.inl rfl : touches S e (S.low e))
  · intro e; exact hits (Or.inr rfl : touches S e (S.high e))
  · intro e v notL notH lo hi
    change (S.row (S.low e):ℕ) ≤ ((S.row v).val:ℚ) at lo
    change (S.row v:ℕ) ≤ ((S.row (S.high e)).val:ℚ) at hi
    have l : S.row (S.low e)<S.row v :=
      lt_of_le_of_ne (by exact_mod_cast lo) (fun h => notL (H.rows h).symm)
    have r : S.row v<S.row (S.high e) :=
      lt_of_le_of_ne (by exact_mod_cast hi) (fun h => notH (H.rows h))
    let E := eventAt S v
    have allports (f : Fin m) (p : port (S.ports v) f) : f∈incident E :=
      H.ends f v ((H.ports f v).mpr p)
    have a := allports _ (Or.inl rfl)
    have b := allports _ (Or.inr (Or.inl rfl))
    have c := allports _ (Or.inr (Or.inr rfl))
    rcases H.through e v l r with west | east
    · have small (f : Fin m) (hf : f∈incident E) : col S e<col S f := by
        have := across u (localSlice v) west (List.mem_append_left E.east hf)
        unfold col; exact_mod_cast this
      exact Or.inr (lt_min (small _ a) (lt_min (small _ b) (small _ c)))
    · have s : ((E.west++incident E)++E.east).Sublist (orderList S) := by
        simpa only [slice,List.append_assoc,E] using localSlice v
      have big (f : Fin m) (hf : f∈incident E) : col S f<col S e := by
        have := across u s (List.mem_append_right E.west hf) east
        unfold col; exact_mod_cast this
      exact Or.inl (max_lt (big _ a) (max_lt (big _ b) (big _ c)))

private theorem entries_length {n m} {S : Schedule n m} {G : Edges n m} (H : Scheduled S G) :
    entries (List.ofFn S.events)≤n*m ∧ (orderList S).length=m := by
  obtain ⟨u,_,sl⟩ := order ([]:List (Fin m)) [] [] _ H.valid .slnil (by simp) (by simp)
  change (orderList S).Nodup at u
  have le : (orderList S).length≤m := by simpa using u.length_le_card
  have cover (e : Fin m) : e∈orderList S := by
    have h := H.ends e (S.low e) (Or.inl rfl)
    apply (sl _ (List.mem_ofFn.mpr ⟨S.row (S.low e),rfl⟩)).subset
    exact List.mem_append_right _ (List.mem_append_left _ h)
  have reverse : m≤(orderList S).length := by
    have h : (Finset.univ : Finset (Fin m))⊆(orderList S).toFinset :=
      fun e _ => List.mem_toFinset.mpr (cover e)
    simpa only [Finset.card_univ,Fintype.card_fin,List.toFinset_card_of_nodup u] using Finset.card_le_card h
  have sum (vs : List (Event (Fin m))) (h : ∀ s∈vs,(slice s).length≤m) :
      entries vs≤vs.length*m := by
    induction vs with
    | nil => simp [entries]
    | cons e es ih =>
      have x := h e (by simp)
      simp only [slice,incident,List.length_append] at x
      have t := ih (fun e he => h e (.tail _ he))
      simp only [entries,List.length_cons,Nat.add_mul,one_mul]; omega
  exact ⟨(sum _ (fun e he => ((sl e he).length_le).trans le)).trans_eq (by simp),
    Nat.le_antisymm le reverse⟩

theorem grid_and_sweep_bound {n m} {S : Schedule n m} {G : Edges n m} (H : Scheduled S G)
    (width : ℕ) :
    (orderList S).length=m ∧ entries (List.ofFn S.events)≤n*m ∧
      sweepWork width 0 (List.ofFn S.events)≤20*(n+1)*(n*m+1)*(width+1) := by
  obtain ⟨nel,edges⟩ := entries_length H
  refine ⟨edges,nel,?_⟩
  have b := work_bound width 0 (List.ofFn S.events)
  simp only [List.length_ofFn,zero_add] at b
  exact b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right nel 1)))

end MostLikelyDelaunay.OrthogonalSweep
