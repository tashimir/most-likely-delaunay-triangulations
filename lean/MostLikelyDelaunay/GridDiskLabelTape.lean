-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPeelComplete
import MostLikelyDelaunay.GridEdgeListProducer

namespace MostLikelyDelaunay.GridDiskLabelTape
open FaceCost FaceCost.Code BitArithmeticWords GridInsertion GridInsertion.RankTape

def rowAt (s : State ℕ) (v : ℕ) : Row := (v,s.x v,s.y v,s.birth v)
def tapeAt (active : List ℕ) (s : State ℕ) : Tape := (s.time,active.map (rowAt s))
def instr (p : Step ℕ) : Instr := (p.vertex,p.left,p.right)

theorem initial (active : List ℕ) (a b : ℕ) :
    Pipeline.initial.val ((a,b),active.map (fun v : ℕ => (v:ℚ)))=tapeAt active (State.init a b) := by
  apply Prod.ext
  · rfl
  · change (active.map _).map _=active.map _
    rw [List.map_map]; apply List.map_congr_left
    intro v _
    change ((v:ℚ),(if decide ((v:ℚ)=b) then 1 else 0),
      (if decide ((v:ℚ)=a) then 1 else 0),(0:ℚ))=_
    simp only [rowAt,State.init,decide_eq_true_eq,Nat.cast_inj]
    split_ifs <;> norm_num

theorem fetch_at {active : List ℕ} (s : State ℕ) {v : ℕ} (present : v∈active) :
    fetch.val (v,(tapeAt active s).2)=rowAt s v := by
  let ys := (tapeAt active s).2
  let test := findWith (sndC : Code (ℚ×List Row) _) (eqQ (left fstC) (left sndC))
  have hit := findWith_val (sndC : Code (ℚ×List Row) _) (eqQ (left fstC) (left sndC)) ((v:ℚ),ys)
  have mem : rowAt s v∈ys := List.mem_map_of_mem present
  have found : ys.find? (fun z : Row => decide ((v:ℚ)=z.1))=some (rowAt s v) := by
    cases hf : ys.find? (fun z : Row => decide ((v:ℚ)=z.1)) with
    | none => have h := List.find?_eq_none.mp hf _ mem; simp [rowAt] at h
    | some w =>
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      have h := List.find?_some (p:=fun z : Row => decide ((v:ℚ)=z.1)) hf
      change decide ((v:ℚ)=i)=true at h
      have eq : v=i := by exact_mod_cast of_decide_eq_true h
      rw [eq]
  have win : test.val ((v:ℚ),ys)=some (rowAt s v) := hit.trans found
  unfold fetch; dsimp only [optionC]
  dsimp only [test,ys] at win
  rw [win]; rfl

theorem update_at (active : List ℕ) (s : State ℕ) (p : Step ℕ) (v : ℕ)
    (left : p.left∈active) (right : p.right∈active) :
    updateRow.val ((tapeAt active s,instr p),rowAt s v)=rowAt (s.grow p) v := by
  let X := fetch.val ((p.left:ℚ),(tapeAt active s).2)
  let Y := fetch.val ((p.right:ℚ),(tapeAt active s).2)
  have hx : X=rowAt s p.left := fetch_at s left
  have hy : Y=rowAt s p.right := fetch_at s right
  change ((v:ℚ),(if decide ((v:ℚ)=p.vertex) then X.2.1+1 else
    if decide (X.2.1<(s.x v:ℚ)) then (s.x v:ℚ)+1 else (s.x v:ℚ)),
    (if decide ((v:ℚ)=p.vertex) then Y.2.2.1+1 else
    if decide (Y.2.2.1<(s.y v:ℚ)) then (s.y v:ℚ)+1 else (s.y v:ℚ)),
    (if decide ((v:ℚ)=p.vertex) then (s.time:ℚ) else (s.birth v:ℚ)))=_
  rw [hx,hy]
  by_cases eq : v=p.vertex
  · subst v; simp [rowAt,State.grow,place]
  · by_cases a : s.x p.left<s.x v <;> by_cases b : s.y p.right<s.y v <;>
      simp [rowAt,State.grow,place,insertAfter,eq,a,b]

theorem advance_at (active : List ℕ) (s : State ℕ) (p : Step ℕ)
    (left : p.left∈active) (right : p.right∈active) :
    advance.val (tapeAt active s,instr p)=tapeAt active (s.grow p) := by
  apply Prod.ext
  · change (s.time:ℚ)+1=((s.time+1:ℕ):ℚ)
    norm_num
  · change (active.map _).map _=active.map _
    rw [List.map_map]; apply List.map_congr_left
    exact fun v _ => update_at active s p v left right

theorem run_at (active : List ℕ) (s : State ℕ) (steps : List (Step ℕ))
    (anchors : ∀ p∈steps,p.left∈active ∧ p.right∈active) :
    (run (tapeAt active s) (steps.map instr)).val=tapeAt active (s.build steps) := by
  induction steps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    have h := anchors p List.mem_cons_self
    change (run (advance.val (tapeAt active s,instr p)) (ps.map instr)).val=_
    rw [advance_at active s p h.1 h.2]
    exact ih (s.grow p) (fun q h => anchors q (.tail _ h))

private theorem build_preserves {s : State ℕ} {v : ℕ} (steps : List (Step ℕ)) (h : s.seen v) :
    (s.build steps).seen v := by
  induction steps generalizing s with
  | nil => exact h
  | cons p ps ih => exact ih (s := s.grow p) (Or.inr h)

theorem anchors_seen (s : State ℕ) (steps : List (Step ℕ)) (good : s.Good) (legal : s.Legal steps) :
    ∀ p∈steps,(s.build steps).seen p.left ∧ (s.build steps).seen p.right := by
  induction steps generalizing s with
  | nil => simp
  | cons p ps ih =>
    intro q h
    rcases List.mem_cons.mp h with rfl|old
    · exact ⟨build_preserves (s:=s.grow q) ps (Or.inr (good.contour.inside _ legal.1.2.1)),
        build_preserves (s:=s.grow q) ps (Or.inr (good.contour.inside _ legal.1.2.2.1))⟩
    · exact ih (s.grow p) (State.extend good legal.1) legal.2 q old

end MostLikelyDelaunay.GridDiskLabelTape
