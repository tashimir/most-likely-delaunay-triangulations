-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputProgram

namespace MostLikelyDelaunay.BitGridInputShell

open FaceCost FaceCost.Code

abbrev Chord := ℕ × ℕ

def crosses (e f : Chord) : Prop := e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2

def Proper (B : ℕ) (es : List Chord) : Prop :=
  (∀ e ∈ es, e.1+1 < e.2 ∧ e.2 ≤ B) ∧ (∀ e ∈ es, ∀ f ∈ es, ¬ crosses e f)

def frame (B : ℕ) (es : List Chord) : List Chord := (0,B)::es

theorem frame_proper {B es} (hB : 2 ≤ B) (h : Proper B es) : Proper B (frame B es) := by
  constructor
  · intro e he
    rcases List.mem_cons.mp he with rfl|hm
    · exact ⟨hB,le_rfl⟩
    · exact h.1 _ hm
  · intro e he f hf hc
    rcases List.mem_cons.mp he with rfl|he <;> rcases List.mem_cons.mp hf with rfl|hf
    · exact (lt_irrefl _ hc.1)
    · exact (Nat.not_lt_of_ge (h.1 _ hf).2) hc.2.2
    · exact Nat.not_lt_zero _ hc.1
    · exact h.2 _ he _ hf hc

theorem chord_free {B es} (hB : 2 ≤ B) (h : Proper B es) :
    ∃ e ∈ frame B es, ∀ f ∈ frame B es, f.1 ≠ e.1+1 ∧ f.2 ≠ e.1+1 := by
  classical
  let ds := frame B es
  have fp := frame_proper hB h
  have ne : ds.toFinset.Nonempty := ⟨(0,B),by simp [ds,frame]⟩
  let g : Chord → ℕ := fun x => x.2-x.1
  obtain ⟨e,he,hm⟩ := Finset.exists_min_image ds.toFinset g ne
  have hem : e ∈ ds := List.mem_toFinset.mp he
  refine ⟨e,hem,?_⟩
  intro f hf
  have eok := (fp.1 e hem).1
  have fok := (fp.1 f hf).1
  have first := fp.2 e hem f hf
  have second := fp.2 f hf e hem
  have narrow := hm f (List.mem_toFinset.mpr hf)
  dsimp [g] at narrow
  unfold crosses at first second
  constructor <;> omega

abbrev Span := ℚ × ℚ
def record (e : Chord) : Span := (e.1,e.2)

def framed : Code (ℚ × List Span) (List Span) :=
  compose appendC (pair (singletonC (pair (constC 0) fstC)) sndC)

def candidate {α : Type} [Width α] (e : Code α Span) := add (left e) (constC 1)

def avoids : Code ((List Span × Span) × Span) Bool :=
  let p := candidate (right fstC)
  ifC (eqQ (left sndC) p) (constC false)
    (ifC (eqQ (right sndC) p) (constC false) (constC true))

def freeTest : Code (List Span × Span) Bool := compose allC (mapWith fstC avoids)

def findEar : Code (List Span) (Option Span) := findWith idC freeTest

def choose : Code (ℚ × List Span) ℚ :=
  compose (optionC findEar (constC 0) (candidate sndC)) framed

private theorem test_iff (ds : List Chord) (e : Chord) :
    freeTest.val (ds.map record, record e) = true ↔
      ∀ f ∈ ds, f.1 ≠ e.1+1 ∧ f.2 ≠ e.1+1 := by
  change ((ds.map record).map (fun f => avoids.val ((ds.map record,record e),f))).all id = true ↔ _
  simp only [List.all_map,List.all_eq_true,Function.comp_apply,id]
  constructor
  · intro hh f hf
    have ht := hh f hf
    change (if decide ((f.1:ℚ)=(e.1:ℚ)+1) then false else
        if decide ((f.2:ℚ)=(e.1:ℚ)+1) then false else true) = true at ht
    simp at ht
    exact_mod_cast ht
  · intro hh f hf
    have hg := hh f hf
    change (if decide ((f.1:ℚ)=(e.1:ℚ)+1) then false else
        if decide ((f.2:ℚ)=(e.1:ℚ)+1) then false else true) = true
    simp
    exact_mod_cast hg

theorem chooses_free {B es} (hB : 2 ≤ B) (h : Proper B es) :
    ∃ c : ℕ, choose.val ((B:ℚ),es.map record) = (c:ℚ) ∧
      0 < c ∧ c < B ∧ ∀ f ∈ es, f.1 ≠ c ∧ f.2 ≠ c := by
  let ds := frame B es
  let p : Span → Bool := fun e => freeTest.val (ds.map record,e)
  have vv : findEar.val (ds.map record)=(ds.map record).find? p := findWith_val ..
  have front : framed.val ((B:ℚ),es.map record) = ds.map record := rfl
  change (∃ c : ℕ, (optionC findEar (constC 0) (candidate sndC)).val
    (framed.val ((B:ℚ),es.map record))=(c:ℚ) ∧ _)
  rw [front]
  obtain ⟨e,he,hfree⟩ := chord_free hB h
  cases hz : (ds.map record).find? p with
  | none =>
    have hn := (List.find?_eq_none.mp hz) (record e) (List.mem_map.mpr ⟨e,he,rfl⟩)
    exact False.elim (hn ((test_iff ds e).2 hfree))
  | some t =>
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hz)
    have hit : p (record f) = true := List.find?_some hz
    have hp := (test_iff ds f).1 hit
    have hs := (frame_proper hB h).1 f hf
    refine ⟨f.1+1,?_,by omega,by omega,fun j hj => hp j (List.mem_cons_of_mem _ hj)⟩
    simp only [optionC,vv,hz]
    change (f.1:ℚ)+1 = ((f.1+1:ℕ):ℚ)
    push_cast; rfl

theorem choose_polynomial :
    ∃ C k : ℕ, ∀ z : ℚ × List Span, width (choose.val z)+choose.cost z ≤ C*(width z+1)^k := by
  obtain ⟨c,k,h⟩ := choose.cap.power
  exact ⟨c,k,fun z => (choose.valid z).trans (h (width z))⟩

end MostLikelyDelaunay.BitGridInputShell
