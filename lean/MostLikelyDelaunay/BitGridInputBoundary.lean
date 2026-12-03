-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputShell

namespace MostLikelyDelaunay.BitGridInputBoundary

open BitGridInputShell

variable {V : Type} {B : ℕ}

def chords (v : Fin (B+1) → V) (adj : V → V → Prop) [DecidableRel adj] : List Chord :=
  (List.finRange (B+1)).flatMap fun i =>
    ((List.finRange (B+1)).filter fun j => decide (i.val+1<j.val ∧ adj (v i) (v j))).map
      (fun j => (i.val,j.val))

theorem mem_chords (v : Fin (B+1) → V) (adj : V → V → Prop) [DecidableRel adj] {e : Chord} :
    e ∈ chords v adj ↔ ∃ i j : Fin (B+1), i.val+1<j.val ∧ adj (v i) (v j) ∧ e=(i.val,j.val) := by
  simp only [chords,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,⟨h,g⟩,rfl⟩
    exact ⟨i,j,h,g,rfl⟩
  · rintro ⟨i,j,h,g,rfl⟩
    exact ⟨i,j,⟨h,g⟩,rfl⟩

def NoCross (v : Fin (B+1) → V) (adj : V → V → Prop) :=
  ∀ a b c d : Fin (B+1), a < b → b < c → c < d → adj (v a) (v c) → ¬adj (v b) (v d)

theorem noCross_proper (v : Fin (B+1) → V) (adj : V → V → Prop) [DecidableRel adj]
    (plane : NoCross v adj) : Proper B (chords v adj) := by
  constructor
  · intro e he
    obtain ⟨i,j,h,_,rfl⟩ := (mem_chords v adj).1 he
    exact ⟨h,Nat.le_of_lt_succ j.isLt⟩
  · intro e he f hf hc
    obtain ⟨a,c,_,ac,rfl⟩ := (mem_chords v adj).1 he
    obtain ⟨b,d,_,bd,rfl⟩ := (mem_chords v adj).1 hf
    exact plane a b c d hc.1 hc.2.1 hc.2.2 ac bd

theorem label_ear (v : Fin (B+1) → V) (adj : V → V → Prop) [DecidableRel adj]
    (hB : 2 ≤ B) (plane : NoCross v adj) (sym : ∀ {a b}, adj a b → adj b a) (irr : ∀ u, ¬adj u u) :
    ∃ i : Fin (B+1),
      choose.val ((B:ℚ),(chords v adj).map record)=(i.val:ℚ) ∧
      0 < i.val ∧ i.val < B ∧
      ∀ j : Fin (B+1), adj (v i) (v j) → j.val+1=i.val ∨ j.val=i.val+1 := by
  obtain ⟨c,eval,pos,cap,avoids⟩ := chooses_free hB (noCross_proper v adj plane)
  let i : Fin (B+1) := ⟨c,by omega⟩
  refine ⟨i,eval,pos,cap,?_⟩
  intro j hj
  change j.val+1=c ∨ j.val=c+1
  by_contra! hn
  rcases lt_trichotomy c j.val with lt|eq|gt
  · have hi : i.val+1<j.val := by change c+1<j.val; omega
    have e := (mem_chords v adj).2 ⟨i,j,hi,hj,rfl⟩
    exact (avoids _ e).1 rfl
  · have eq' : i=j := Fin.ext eq
    exact irr (v j) (eq' ▸ hj)
  · have hi : j.val+1 < i.val := by change j.val+1<c; omega
    have e := (mem_chords v adj).2 ⟨j,i,hi,sym hj,rfl⟩
    exact (avoids _ e).2 rfl

theorem fresh_fan {l r : V} {inner : List V} {boundary : List V} {adjacent : V → Prop}
    (neighbors : (l::(inner++[r])).Nodup) (edges : ∀ u ∈ inner, adjacent u)
    (free : ∀ u ∈ boundary, adjacent u → u=l ∨ u=r) :
    ∀ u ∈ inner, u ∉ boundary := by
  intro u hu hub
  have nl : l ∉ inner++[r] := (List.nodup_cons.mp neighbors).1
  have nr : r ∉ inner := fun hr => (List.nodup_append.mp (List.nodup_cons.mp neighbors).2).2.2 r hr r (by simp) rfl
  rcases free u hub (edges _ hu) with rfl|rfl
  · exact nl (List.mem_append_left _ hu)
  · exact nr hu

theorem splice_simple {left right : V} {v : V} {p m s : List V}
    (before : (p++left::v::right::s).Nodup) (middle : m.Nodup)
    (fresh : ∀ u ∈ m, u ∉ p++left::v::right::s) :
    (p++left::(m++right::s)).Nodup := by
  have old := List.nodup_append.mp before
  have left' := List.nodup_cons.mp old.2.1
  have rest := List.nodup_cons.mp left'.2
  apply List.nodup_append.mpr
  refine ⟨old.1,List.nodup_cons.mpr ⟨?_,?_⟩,?_⟩
  · intro h
    rcases List.mem_append.mp h with hl|hr
    · exact fresh left hl (by simp)
    · exact left'.1 (by simp [hr])
  · apply List.nodup_append.mpr
    refine ⟨middle,rest.2,?_⟩
    rintro u hu _ hr rfl
    exact fresh u hu (by simp [hr])
  · rintro u hu _ h rfl
    rcases List.mem_cons.mp h with rfl|hm
    · exact old.2.2 _ hu _ (by simp) rfl
    · rcases List.mem_append.mp hm with hi|hs
      · exact fresh _ hi (by simp [hu])
      · exact old.2.2 _ hu _ (by simp [hs]) rfl

end MostLikelyDelaunay.BitGridInputBoundary
