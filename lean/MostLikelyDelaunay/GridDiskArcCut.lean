-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskBoundaryCut
import MostLikelyDelaunay.BitGridInputBoundary

namespace MostLikelyDelaunay.GridDiskArcCut
open GridDiskCycleColours GridDiskWalkColours GridDiskBoundaryCut

variable {V E F : Type*} [DecidableEq E]

def arc (edge : ℕ → E) (i : ℕ) : ℕ → List E
  | 0 => []
  | k+1 => edge i :: arc edge (i+1) k

omit [DecidableEq E] in
theorem in_arc (edge : ℕ → E) (i k : ℕ) (e : E) :
    e∈arc edge i k ↔ ∃ j : ℕ, (i ≤ j) ∧ (j < (i + k)) ∧ edge j = e := by
  induction k generalizing i with
  | zero => simp [arc]; omega
  | succ k ih =>
    rw [arc,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨j,a,b,eq⟩)
      · exact ⟨i,le_rfl,by omega,rfl⟩
      · exact ⟨j,by omega,by omega,eq⟩
    · rintro ⟨j,a,b,eq⟩
      rcases eq_or_lt_of_le a with rfl|less
      · exact .inl eq.symm
      · exact .inr ⟨j,by omega,by omega,eq⟩

omit [DecidableEq E] in
theorem arc_simple (edge : ℕ → E) (i k : ℕ) {B : ℕ} (bound : i+k≤B)
    (unique : ∀ a<B,∀ b<B,edge a=edge b → a=b) :
    (arc edge i k).Nodup := by
  induction k generalizing i with
  | zero => simp [arc]
  | succ k ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih _ (by omega)⟩
    intro mem
    obtain ⟨j,lo,hi,eq⟩ := (in_arc ..).1 mem
    have := unique j (by omega) i (by omega) eq
    omega

omit [DecidableEq E] in
theorem arc_trail (G : GraphData V E) (v : ℕ → V) (edge : ℕ → E) (i k : ℕ) {B : ℕ}
    (bound : i+k≤B) (step : ∀ j<B,(G.ends (edge j)=(v j,v (j+1)) ∨ G.ends (edge j)=(v (j+1),v j)) ∧ v j≠v (j+1)) :
    Trail G (v i) (arc edge i k) (v (i+k)) := by
  induction k generalizing i with
  | zero => exact .stop _
  | succ k ih =>
    obtain ⟨ends,ne⟩ := step i (by omega)
    exact .cons ends ne (by convert ih (i+1) (by omega) using 2; omega)

theorem marked {es : List E} (simple : es.Nodup) (e : E) : mark es e=decide (e∈es) := by
  induction es with
  | nil => simp [mark]
  | cons a es ih =>
    rw [mark,ih (List.nodup_cons.mp simple).2]
    by_cases eq : e=a
    · subst e; simp [(List.nodup_cons.mp simple).1]
    · simp [eq]

theorem interleaved_impossible (G : GraphData V E) [DecidableEq V] (sides : E → F × F)
    (fill : ∀ {v es},Trail G v es v → ∃ f,jump sides f=mark es)
    (boundary : ℕ → V) (edge : ℕ → E) (B a b c d : ℕ) (hab : a<b) (hbc : b<c)
    (hcd : c<d) (last : d≤B)
    (step : ∀ j<B,(G.ends (edge j)=(boundary j,boundary (j+1)) ∨
      G.ends (edge j)=(boundary (j+1),boundary j)) ∧ boundary j≠boundary (j+1))
    (unique : ∀ i<B,∀ j<B,edge i=edge j → i=j)
    (ac bd : E) (acEnds : G.ends ac=(boundary c,boundary a) ∨ G.ends ac=(boundary a,boundary c))
    (distinct : boundary c≠boundary a) (inner : ∀ j<B,edge j≠ac)
    (outside x y u v : F) (left right : List E)
    (startB : SideOf sides (edge (b-1)) outside x) (startD : SideOf sides (edge (d-1)) outside y)
    (leftFan : Flanks sides x left u) (rightFan : Flanks sides y right v)
    (apart : ∀ e∈left++right,e≠ac ∧ ∀ j<B,e≠edge j)
    (atB : bd∈left) (atD : bd∈right) : False := by
  let path := arc edge a (c-a)
  have len : a+(c-a)=c := by omega
  have tour : Trail G (boundary c) (ac::path) (boundary c) := .cons acEnds distinct
    (by simpa only [len,path] using arc_trail G boundary edge a (c-a) (by omega) step)
  obtain ⟨col,colour⟩ := fill tour
  have outsidePath : ac∉path := by
    intro h
    obtain ⟨j,_,l,eq⟩ := (in_arc ..).1 h
    exact inner j (by omega) eq
  have sp := List.nodup_cons.mpr ⟨outsidePath,arc_simple edge a (c-a) (by omega) unique⟩
  have hl : edge (b-1)∈path := (in_arc ..).2 ⟨b-1,by omega,by omega,rfl⟩
  have hr : edge (d-1)∉path := by
    intro h
    obtain ⟨j,_,l,eq⟩ := (in_arc ..).1 h
    have := unique j (by omega) (d-1) (by omega) eq
    omega
  have clear (e : E) (h : e∈left++right) : jump sides col e=false := by
    rw [colour,marked sp]
    apply decide_eq_false
    rw [List.mem_cons]
    intro hits
    rcases hits with eq|mem
    · exact (apart _ h).1 eq
    · obtain ⟨j,_,l,eq⟩ := (in_arc ..).1 mem
      exact (apart _ h).2 j (by omega) eq.symm
  apply forbid_shared_chord sides col outside startB startD leftFan rightFan _ _
    (fun e h => clear e (List.mem_append_left _ h)) (fun e h => clear e (List.mem_append_right _ h)) atB atD
  · rw [colour,marked sp]; simp [hl]
  · rw [colour,marked sp]; simp [hr,inner (d-1) (by omega)]

end MostLikelyDelaunay.GridDiskArcCut
