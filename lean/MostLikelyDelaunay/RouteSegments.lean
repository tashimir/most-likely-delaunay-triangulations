-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RouteGeometry

namespace MostLikelyDelaunay.RouteSegments

open RouteGeometry

inductive Segment
  | horizontal (y lo hi : ℤ)
  | vertical (x lo hi : ℤ)
  deriving Repr, DecidableEq

def lies : Segment → Lattice → Prop
  | .horizontal y l r, p => p.2=y ∧ l≤p.1 ∧ p.1≤r
  | .vertical x b t, p => p.1=x ∧ b≤p.2 ∧ p.2≤t

def evenCorners : Segment → Prop
  | .horizontal y l r => y%2=0 ∧ l%2=0 ∧ r%2=0
  | .vertical x b t => x%2=0 ∧ b%2=0 ∧ t%2=0

def transverse (s : Segment) (p q : Lattice) : Prop :=
  match s with
  | .horizontal .. => p.1≠q.1
  | .vertical .. => p.2≠q.2

def edge (s : Segment) (p q : Lattice) :=
  lies s p ∧ lies s q ∧ adjacent p q ∧ transverse s p q

theorem edge_from_endpoints {a b : Segment} {p q : Lattice}
    (av : evenCorners a) (bv : evenCorners b) (pa : lies a p) (qb : lies b q)
    (step : adjacent p q) : edge a p q ∨ edge b p q := by
  cases a <;> cases b <;>
    simp only [evenCorners,lies] at av bv pa qb <;>
    simp only [edge,lies,transverse,adjacent] at step ⊢ <;> omega

theorem induced_edges (ss : List Segment) (even : ∀ s∈ss, evenCorners s) (p q : Lattice) :
    ((∃ s∈ss, lies s p) ∧ (∃ t∈ss, lies t q) ∧ adjacent p q) ↔
      ∃ s∈ss, edge s p q := by
  constructor
  · rintro ⟨⟨a,ha,pa⟩,⟨b,hb,qb⟩,step⟩
    rcases edge_from_endpoints (even a ha) (even b hb) pa qb step with h|h
    · exact ⟨a,ha,h⟩
    · exact ⟨b,hb,h⟩
  · rintro ⟨s,hs,px,qx,h,_⟩
    exact ⟨⟨s,hs,px⟩,⟨s,hs,qx⟩,h⟩

theorem midpoint_even (e : Corridor) (lo : e.low%4=0) (hi : e.high%4=0) :
    mid e%2=0 ∧ (mid e+2)%2=0 := by
  unfold mid; omega

end MostLikelyDelaunay.RouteSegments
