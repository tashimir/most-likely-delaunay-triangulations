-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskExposure

namespace MostLikelyDelaunay.GridDiskFan

open GridDiskStars
variable {V : Type} [DecidableEq V]

private theorem filter_away (z : V) (xs : List V) (hz : z∉xs) :
    xs.filter (fun x => decide (x≠z))=xs :=
  List.filter_eq_self.mpr (fun _ hv => decide_eq_true (fun e => hz (e ▸ hv)))

private theorem trimmed_sector {l r z : V} {ns mid : List V}
    (sc : Sector l z ns (mid++[r])) (away : z∉l::(mid++[r])) :
    Sector l r (ns.filter (fun x => decide (x≠z))) mid := by
  obtain ⟨p,s,rfl,order⟩ := sc
  have dl : l≠z := fun e => away (e ▸ List.mem_cons_self)
  have dm : z∉mid++[r] := fun e => away (.tail _ e)
  let keep := fun x => decide (x≠z)
  refine ⟨p.filter keep,s.filter keep,?_,?_⟩
  · simp [keep,dl]
  · rw [←List.filter_append,order,List.filter_append]
    rw [filter_away z _ dm]; simp [keep]

omit [DecidableEq V] in
private theorem at_head {z x u : V} {xs : List V} (clean : z∉x::xs) (p : path z (x::xs) z u) :
    u=x := by
  rcases p with (⟨_,e⟩|⟨e,_⟩)|inside
  · exact e
  · exact (clean (e ▸ List.mem_cons_self)).elim
  · exact (clean (endpoints inside).1).elim

theorem trim_boundary {T : Faces V} {v l z r : V} {ns mid : List V}
    (alive : v≠z) (rl : r≠l) (sp : ns.Nodup)
    (stored : Sector l z ns mid ∨ Sector l z ns.reverse mid)
    (link : Link T v (path l (mid++[z]))) (removedFace : T v z r) :
    let active := ns.filter (fun x => decide (x≠z))
    ∃ rest, mid=rest++[r] ∧ (Sector l r active rest ∨ Sector l r active.reverse rest) ∧
      Link (erase T z) v (path l (rest++[r])) := by
  have shape : (l::(mid++[z])).Nodup := stored.elim (fun h => sector_simple h sp)
    (fun h => sector_simple h (by simpa using sp))
  have avoidance : z∉l::mid := by
    have separated := (List.nodup_append.mp (show ((l::mid)++[z]).Nodup from shape)).2.2
    exact fun e => separated _ e _ List.mem_cons_self rfl
  have rl' : z≠l := fun e => avoidance (e ▸ List.mem_cons_self)
  have rev := (reverse_path l z mid z r).1 ((link _ _).1 removedFace)
  cases eq : mid.reverse with
  | nil =>
    rw [eq] at rev
    have only := at_head (show z∉[l] by simpa using rl') rev
    exact (rl only).elim
  | cons x xs =>
    have decomp : mid=xs.reverse++[x] := by simpa using congrArg List.reverse eq
    have clean : z∉mid.reverse++[l] := by simpa [and_comm] using avoidance
    rw [eq] at rev clean
    have atx : r=x := at_head clean rev
    subst x
    rw [decomp] at avoidance link stored
    refine ⟨xs.reverse,decomp,?_,shorten_last alive avoidance link⟩
    rcases stored with f|b
    · exact Or.inl (trimmed_sector f avoidance)
    · apply Or.inr
      simpa using trimmed_sector b avoidance

end MostLikelyDelaunay.GridDiskFan
