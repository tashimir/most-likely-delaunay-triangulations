-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarRing

namespace MostLikelyDelaunay.GridCollarBoundary
open GridDiskStars GridDiskFan

variable {V : Type} [DecidableEq V]

private def Inside (l r : V) (xs : List V) := ∃ p s,xs=p++l::r::s

omit [DecidableEq V] in
private theorem linear_corner {l r x : V} {xs : List V} (h : path x xs l r) :
    Inside l r (x::xs) ∨ Inside r l (x::xs) := by
  induction xs generalizing x with
  | nil => exact h.elim
  | cons y ys ih =>
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|h
    · exact Or.inl ⟨[],_,rfl⟩
    · exact Or.inr ⟨[],_,rfl⟩
    · rcases ih h with ⟨p,s,e⟩|⟨p,s,e⟩
      · exact Or.inl ⟨x::p,s,congrArg (x::·) e⟩
      · exact Or.inr ⟨x::p,s,congrArg (x::·) e⟩

omit [DecidableEq V] in
private theorem ring_corner {l r x : V} {xs : List V} (diff : l≠r) (h : ring x xs l r) :
    consecutive l r (x::xs) ∨ consecutive r l (x::xs) := by
  cases tail : xs.reverse with
  | nil =>
    have nil : xs=[] := by simpa using tail
    subst xs
    simp only [ring,List.nil_append,path,side,or_self,or_false] at h
    exact (diff (h.1.trans h.2.symm)).elim
  | cons z zs =>
    have last : xs=zs.reverse++[z] := by simpa using congrArg List.reverse tail
    rw [last] at h ⊢
    have e := (cut_path x zs.reverse z [x] l r).1
      (show path x (zs.reverse++z::[x]) l r by simpa [ring] using h)
    rcases e with f|g
    · exact (linear_corner f).imp Or.inl Or.inl
    · rcases g with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|no
      · exact Or.inl (Or.inr ⟨zs.reverse,rfl⟩)
      · exact Or.inr (Or.inr ⟨zs.reverse,rfl⟩)
      · exact no.elim

omit [DecidableEq V] in
private theorem start_sector {T : Faces V} {u l r : V} {ns xs : List V}
    (old : Interior T u ns) (sector : Sector l r ns xs) :
    Link T u (ring l (xs++[r])) := by
  obtain ⟨x,ys,first,word⟩ := old
  obtain ⟨prior,after,cut,tail⟩ := sector
  rw [←tail]
  cases prior with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj (show x::ys=l::after from first.symm.trans cut)
    simpa using word
  | cons p ps =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj (show x::ys=p::(ps++l::after) from first.symm.trans cut)
    exact fun a b => (word a b).trans (rotate_ring _ _ _ _ _ _)

private theorem ordered_exterior {faces : Finset (Finset V)} {u l r : V} {ns : List V}
    (ul : u≠l) (ur : u≠r) (nd : ns.Nodup) (deg : 3≤ns.length)
    (old : Interior (triangles faces) u ns) (angle : consecutive r l ns) :
    Exterior (triangles (faces.erase {u,l,r})) u ns l r := by
  obtain ⟨mid,cut⟩ := interior_sector angle
  cases mid with
  | nil =>
    obtain ⟨p,s,rfl,h⟩ := cut
    have size := congrArg List.length h
    simp only [List.length_append,List.length_cons,List.length_nil] at size deg
    omega
  | cons x xs =>
    exact exterior ul ur (sector_simple cut nd) (Or.inl cut) (start_sector old cut)

theorem puncture {faces : Finset (Finset V)} {u l r : V} {ns : List V}
    (ul : u≠l) (ur : u≠r) (lr : l≠r) (nd : ns.Nodup) (deg : 3≤ns.length)
    (old : Interior (triangles faces) u ns) (tri : triangles faces u l r) :
    Exterior (triangles (faces.erase {u,l,r})) u ns l r := by
  obtain ⟨x,xs,eq,link⟩ := old
  rcases ring_corner lr ((link _ _).1 tri) with a|a
  · rw [←eq] at a
    have result := flip_chart (ordered_exterior ur ul nd deg ⟨x,xs,eq,link⟩ a)
    rwa [Finset.pair_comm r l] at result
  · rw [←eq] at a
    exact ordered_exterior ul ur nd deg ⟨x,xs,eq,link⟩ a

end MostLikelyDelaunay.GridCollarBoundary
