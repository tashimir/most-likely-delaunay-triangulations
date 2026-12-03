-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskStars

namespace MostLikelyDelaunay.GridDiskStars

variable {V : Type} [DecidableEq V]

def sides (x : V) : List V → List (Finset V)
  | [] => []
  | y::ys => {x,y} :: sides y ys

private theorem endpoints_mem {x : V} {xs : List V} {e : Finset V} (h : e∈sides x xs) :
    ∀ a∈e, a∈x::xs := by
  induction xs generalizing x with
  | nil => simp [sides] at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|he
    · simp
    · exact fun v hv => .tail _ (ih he v hv)

theorem path_distinct (x : V) (xs : List V) (h : (x::xs).Nodup) : (sides x xs).Nodup := by
  induction xs generalizing x with
  | nil => simp [sides]
  | cons y ys ih =>
    apply List.nodup_cons.mpr
    have rest := List.nodup_cons.mp h
    exact ⟨fun repeated => rest.1 (endpoints_mem repeated x (by simp)),ih _ rest.2⟩

theorem n_sides (x : V) (xs : List V) : (sides x xs).length=xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [sides,ih]

def lowerStar (cells : Finset (Finset V)) (v : V) := cells.filter (fun s => v∈s)
def remainder (cells : Finset (Finset V)) (v : V) := cells.filter (fun s => v∉s)

theorem partition (cells : Finset (Finset V)) (z : V) :
    cells.card = (lowerStar cells z).card+(remainder cells z).card := by
  exact (Finset.card_filter_add_card_filter_not _).symm

private theorem insert_injective_away (z : V) {C : Finset (Finset V)}
    (away : ∀ e∈C,z∉e) : Set.InjOn (insert z) (C:Set (Finset V)) := by
  intro e he f hf eq
  have h := congrArg (fun s : Finset V => s.erase z) eq
  simpa [away _ he,away _ hf] using h

theorem disk_euler (E F : Finset (Finset V)) (z l : V) (xs : List V)
    (distinct : (l::xs).Nodup) (away : z∉l::xs)
    (edges : lowerStar E z=(l::xs).toFinset.image (fun v => {z,v}))
    (faces : lowerStar F z=(sides l xs).toFinset.image (insert z)) (vertices : ℕ)
    (euler : vertices+F.card=E.card+1) (present : 0<vertices) :
    (lowerStar E z).card=xs.length+1 ∧ (lowerStar F z).card=xs.length ∧
    (vertices-1)+(remainder F z).card=(remainder E z).card+1 := by
  have hE : (lowerStar E z).card=xs.length+1 := by
    rw [edges,Finset.card_image_of_injOn]
    · simpa only [List.length_cons] using List.toFinset_card_of_nodup distinct
    · intro a ha b hb eq
      have ha' : a≠z := fun h => away (h ▸ List.mem_toFinset.mp ha)
      have hb' : b≠z := fun h => away (h ▸ List.mem_toFinset.mp hb)
      have d := congrArg (fun s : Finset V => s.erase z) eq
      simpa [ha',hb',Ne.symm ha',Ne.symm hb'] using d
  have hF : (lowerStar F z).card=xs.length := by
    rw [faces,Finset.card_image_of_injOn]
    · rw [List.toFinset_card_of_nodup (path_distinct _ _ distinct),n_sides]
    · exact insert_injective_away _ (fun e he hz => away (endpoints_mem (List.mem_toFinset.mp he) _ hz))
  have e := partition E z; have f := partition F z
  exact ⟨hE,hF,by omega⟩

end MostLikelyDelaunay.GridDiskStars
