-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellRealizationFamily

namespace MostLikelyDelaunay.CellRealization

def opposite (d : Dir) := turn (turn d)
def clockwise (d : Dir) := turn (opposite d)

def cycleCell (z : Grid) (outgoing incoming : Dir) (t : ℚ) : Cell :=
  ⟨z,outgoing,if incoming=opposite outgoing then .straightDown
    else if incoming=turn outgoing then .cornerDown else .cornerUp,t⟩

def bridgeCell (z : Grid) (t' : ℚ) : Cell := ⟨z,.west,.cornerDown,t'⟩

theorem cycle_ports (z : Grid) (a b : Dir) (t : ℚ) (h : a≠b) :
    ports (cycleCell z a b t) = [a,b,if b=opposite a then clockwise a else opposite b] := by
  cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

theorem bridge_ports (z : Grid) (t' : ℚ) : ports (bridgeCell z t')=[.west,.south,.north] := rfl

inductive Role | cycle (outgoing incoming : Dir) | bridge
  deriving DecidableEq

def cellAt (z : Grid) (r : Role) (t : ℚ) : Cell :=
  match r with
  | .cycle a b => cycleCell z a b t
  | .bridge => bridgeCell z t

private theorem position_cellAt (z : Grid) (r : Role) (t : ℚ) : (cellAt z r t).pos=z := by
  cases r <;> rfl

def ContactPattern (zs : List Grid) (role : Grid → Role) : Prop :=
  ∀ z∈zs, match role z with
  | .cycle a b => a≠b ∧ ∀ d : Dir, next z d∈zs →
        d=a ∨ d=b ∨ (b≠opposite a ∧ d=opposite b)
  | .bridge => ∀ d : Dir, next z d∈zs → d=.north ∨ d=.south

theorem from_contacts (zs : List Grid) (role : Grid → Role) (t : Grid → ℚ)
    (layout : ContactPattern zs role) :
    Routed (zs.map (fun z => cellAt z (role z) (t z))) := by
  constructor
  · intro c hc b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    rw [position_cellAt,position_cellAt]; intro h; rw [h]
  · intro c hc b hb d hit
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    rw [position_cellAt,position_cellAt] at hit
    have neighbor : next i d∈zs := hit ▸ hj
    have L := layout i hi
    cases tag : role i with
    | cycle a b =>
      rw [tag] at L
      change d∈ports (cycleCell i a b (t i))
      rw [cycle_ports _ _ _ _ L.1]
      rcases L.2 d neighbor with rfl|rfl|⟨turns,rfl⟩ <;> simp_all
    | bridge =>
      rw [tag] at L
      change d∈ports (bridgeCell i (t i))
      rw [bridge_ports]
      rcases L d neighbor with rfl|rfl <;> decide

def dirs : List Dir := [.east,.north,.west,.south]

def degree (zs : List Grid) (z : Grid) := (dirs.filter fun d => decide (next z d∈zs)).length

def missing (zs : List Grid) (z : Grid) : Dir :=
  if next z .east ∉ zs then .east else
  if next z .north ∉ zs then .north else
  if next z .west ∉ zs then .west else .south

theorem missing_free {zs : List Grid} {z : Grid} (h : degree zs z≤3) :
    next z (missing zs z) ∉ zs := by
  by_cases e : next z .east∈zs <;> by_cases n : next z .north∈zs <;> by_cases w : next z .west∈zs <;>
    simp [missing,e,n,w]
  intro s
  simp [degree,dirs,e,n,w,s] at h

def defaultCell (zs : List Grid) (param : Grid → ℚ) (z : Grid) : Cell :=
  ⟨z,clockwise (missing zs z),.straightDown,param z⟩

private theorem default_ports (d u : Dir) (h : u≠d) :
    u ∈ [clockwise d, facing (clockwise d) .west, facing (clockwise d) .south] := by
  cases d <;> cases u <;> first | exact False.elim (h rfl) | decide

theorem default_routed (zs : List Grid) (param : Grid → ℚ) (degree_three : ∀ z∈zs, degree zs z≤3) :
    Routed (zs.map (defaultCell zs param)) := by
  constructor
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact congrArg (defaultCell zs param)
  · intro a ha b hb d h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    change j=next i d at h
    exact default_ports _ _ (fun e => missing_free (degree_three i hi) (by rwa [← e,← h]))

theorem complete_degree_three (zs : List Grid) (param : Grid → ℚ)
    (degree_three : ∀ z∈zs, degree zs z≤3) (range : ∀ z∈zs, 0<param z ∧ param z<1/4) :
    let cells := zs.map (defaultCell zs param)
    CompletionTheorem.Specification (allSites cells) (centres cells) := by
  intro cells
  obtain ⟨_,_,complete⟩ := complete_from_cells
  apply (complete cells (default_routed zs param degree_three) ?_).1
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  exact range z hz

end MostLikelyDelaunay.CellRealization
